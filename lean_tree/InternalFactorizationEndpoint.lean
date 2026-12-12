import CompatiblePairColoringEndpoint

/-!
# Internal factorization endpoint

The compatible pair-coloring endpoint has a particularly strong but structurally simple
sufficient form.  Give distinct colors to distinct large blocks.  Then require that a color
assigned to a large block never crosses from a vertex of that block to an outside vertex in
the complete pair coloring.  If a vertex of the block is incident to that color at all, its
partner is therefore inside the same block; otherwise the vertex simply misses that color.
No anchors or cross-block shields are needed.

Computationally this stronger route is feasible on tested depth-eleven rows.  Mathematically
it isolates a clean completion problem: extend at most eleven low-multiplicity precolored
internal matchings to a near-one-factorization of `K13`.
-/

namespace InternalFactorizationEndpoint

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open FiniteH4SupportSplitSharpened
open LowcliqueCriticalOrHighPairDichotomy
open CompatiblePairColoringEndpoint

/-- Strong internal factorization certificate: a proper complete-pair coloring and distinct
large-block colors whose color classes never cross from a large block to its complement. -/
def InternalFactorizationCertificate (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ pc cl : Finset (Fin 13) → Fin 13,
    (∀ e : Finset (Fin 13), e.card = 2 →
      ∀ f : Finset (Fin 13), f.card = 2 → e ≠ f → (e ∩ f).Nonempty → pc e ≠ pc f) ∧
    (∀ A ∈ largeBlocks L, ∀ B ∈ largeBlocks L, A ≠ B → cl A ≠ cl B) ∧
    ∀ B ∈ largeBlocks L, ∀ x ∈ B, ∀ y : Fin 13, x ≠ y →
      pc ({x, y} : Finset (Fin 13)) = cl B → y ∈ B

/-- Every internal factorization certificate is a compatible pair-coloring certificate. -/
theorem compatiblePairColoringCertificate_of_internal
    (L : Finset (Finset (Fin 13)))
    (hcert : InternalFactorizationCertificate L) :
    CompatiblePairColoringCertificate L := by
  classical
  obtain ⟨pc, cl, hpproper, hinj, hinternal⟩ := hcert
  refine ⟨pc, cl, hpproper, ?_, ?_⟩
  · intro A hA B hB hne hmeet
    exact hinj A hA B hB hne
  · intro B hB x hx y hxy hpc
    exact ⟨B, hB, hx, hinternal B hB x hx y hxy hpc⟩

/-- Structural target in the internal factorization form. -/
def InternalFactorizationStructuralEndpoint : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((largeBlocks L).biUnion id).card = 13 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    (∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) →
    InternalFactorizationCertificate L

/-- The internal factorization target implies the weaker compatible-pair target. -/
theorem compatiblePairColoringStructuralEndpoint_of_internal
    (hi : InternalFactorizationStructuralEndpoint) :
    CompatiblePairColoringStructuralEndpoint := by
  intro L S hcore hsize hle5 hlin hcov hsupport hcolor hpv
  exact compatiblePairColoringCertificate_of_internal L
    (hi L S hcore hsize hle5 hlin hcov hsupport hcolor hpv)

/-- The internal factorization target therefore closes the sharpened high-pair endpoint. -/
theorem highPairColorableSupport13Endpoint_of_internalFactorization
    (hi : InternalFactorizationStructuralEndpoint) :
    HighPairColorableSupport13ColorableEndpoint := by
  exact highPairColorableSupport13Endpoint_of_compatiblePairColoring
    (compatiblePairColoringStructuralEndpoint_of_internal hi)

#print axioms compatiblePairColoringCertificate_of_internal
#print axioms compatiblePairColoringStructuralEndpoint_of_internal
#print axioms highPairColorableSupport13Endpoint_of_internalFactorization

end InternalFactorizationEndpoint
