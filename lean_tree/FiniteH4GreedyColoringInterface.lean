import FiniteH4CanonicalCertificateInterface
import E19m.GreedyTerminalBridge

/-!
# Finite dense H4 from canonical enumeration plus deterministic greedy replay

The terminal layer does not need to export packed colour certificates.  It is enough
that every canonical row passes the deterministic greedy replay: the soundness theorem
for that replay already yields a proper colouring of the row's pair-completion.  This
interface therefore avoids storing or validating the much larger packed colouring
object inside the enumeration pipeline.
-/

namespace FiniteH4GreedyColoringInterface

open Finset
open scoped Classical
open E19Atomic E19AtomicMask E19Split E19GreedyTerminal
open FiniteH4MasterIntegration
open FiniteH4CanonicalCertificateInterface FiniteH4ExactLeafInterface

/-- Algorithm-agnostic terminal obligation parameterized by the canonical-row predicate:
every canonical row has a proper colouring of its implicit pair completion.  Concrete
shards may use any verified deterministic replay procedure. -/
def DenseCanonicalProperColoringEndpoint (RowOK : List Nat → Prop) : Prop :=
  ∀ large : List Nat, RowOK large →
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

/-- Transport a proper colouring of a decoded block family along a vertex permutation. -/
theorem proper_coloring_transport_blocks {blocks : List Nat}
    (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13)))
    (hproper0 : ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ blocks.toFinset.image (decode 13) →
      B ∈ blocks.toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B)
    (htrans : F = (blocks.toFinset.image (decode 13)).image
      (Finset.map e.toEmbedding)) :
    ∃ cl : F → Fin 13, ∀ A B : F, A ≠ B →
      (A.val ∩ B.val).Nonempty → cl A ≠ cl B := by
  classical
  obtain ⟨c0,hproper⟩ := hproper0
  have pre_mem {A : Finset (Fin 13)} (hA : A ∈ F) :
      A.map e.symm.toEmbedding ∈ blocks.toFinset.image (decode 13) := by
    have him : A ∈ (blocks.toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rwa [htrans] at hA
    obtain ⟨a0,ha0,rfl⟩ := mem_image.mp him
    have hback : (a0.map e.toEmbedding).map e.symm.toEmbedding = a0 := by
      ext x
      simp
    rwa [hback]
  refine ⟨fun A => c0 (A.val.map e.symm.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hmeetpre : ((A.val.map e.symm.toEmbedding) ∩
      (B.val.map e.symm.toEmbedding)).Nonempty := by
    rw [← Finset.map_inter]
    exact hmeet.map
  exact hproper _ _ (pre_mem A.property) (pre_mem B.property)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h))) hmeetpre

/-- Enumeration completeness plus greedy-replay acceptance closes the exact finite
dense H4 leaf. -/
theorem finiteDenseH4_of_denseCanonicalGreedyColoring
    {RowOK : List Nat → Prop}
    (henum : DenseCanonicalEnumerationEndpoint RowOK)
    (hcolor : DenseCanonicalProperColoringEndpoint RowOK) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  have hinput : ExactH4Input L :=
    ⟨hsize, hmax5, hlin, hcov, hcard55, hm6, hm11, hsupport12, hcore, hpairdeg4, hnosharp⟩
  obtain ⟨large,hrow,e,htrans⟩ := henum L hinput
  exact proper_coloring_transport_blocks e L (hcolor large hrow) htrans

#print axioms proper_coloring_transport_blocks
#print axioms finiteDenseH4_of_denseCanonicalGreedyColoring

end FiniteH4GreedyColoringInterface
