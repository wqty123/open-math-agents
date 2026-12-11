import HighPairFournierConcrete

/-!
# Union of vertex-disjoint low-matching certificates

Star deletions and internal feedback matchings can be constructed separately.  If every edge
colored by the first partial assignment is vertex-disjoint from every edge colored by the
second, their union is again a valid low-matching certificate, regardless of the actual colors.
This is the composition step used by support-twelve rainbow-star feedback constructions.
-/

namespace LowCertificateUnion

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open LowcliqueCriticalOrHighPairDichotomy
open LowcliqueHighPairLocalCases
open HighPairR1R2Reduction
open HighPairEdgeColorReduction
open HighPairListEdgeColorReduction
open HighPairFournierReduction

/-- Union of two partial low-color assignments, with the first taking precedence. -/
def lowUnion (L : Finset (Finset (Fin 13)))
    (low₁ low₂ : pairBlocks L → Option (Fin 5)) :
    pairBlocks L → Option (Fin 5) :=
  fun E => match low₁ E with
    | some c => some c
    | none => low₂ E

lemma lowUnion_eq_left_of_some (L : Finset (Finset (Fin 13)))
    {low₁ low₂ : pairBlocks L → Option (Fin 5)}
    {E : pairBlocks L} {c : Fin 5} (h : low₁ E = some c) :
    lowUnion L low₁ low₂ E = some c := by
  simp [lowUnion, h]

lemma lowUnion_eq_right_of_none (L : Finset (Finset (Fin 13)))
    {low₁ low₂ : pairBlocks L → Option (Fin 5)}
    {E : pairBlocks L} (h : low₁ E = none) :
    lowUnion L low₁ low₂ E = low₂ E := by
  simp [lowUnion, h]

/-- Vertex-disjoint partial low certificates compose.  The disjointness condition is
intentionally strong: every edge colored by the first certificate is disjoint from every edge
colored by the second.  In the rainbow-star application this holds because the internal
matching is chosen away from all star endpoints and cannot contain the high-degree center. -/
theorem lowMatchingCertificate_lowUnion
    (c5 : largeBlocks L → Fin 5)
    (low₁ low₂ : pairBlocks L → Option (Fin 5))
    (h₁ : LowMatchingCertificate L c5 low₁)
    (h₂ : LowMatchingCertificate L c5 low₂)
    (hdisj : ∀ E F : pairBlocks L,
      (low₁ E).isSome → (low₂ F).isSome → ¬ (E.1 ∩ F.1).Nonempty) :
    LowMatchingCertificate L c5 (lowUnion L low₁ low₂) := by
  classical
  constructor
  · intro E c hc B hinter
    cases hE1 : low₁ E with
    | some c1 =>
        have hcE : lowUnion L low₁ low₂ E = some c1 := lowUnion_eq_left_of_some L hE1
        have cc : c1 = c := Option.some.inj (hcE.symm.trans hc)
        subst c1
        exact h₁.1 E c hE1 B hinter
    | none =>
        have hcE : lowUnion L low₁ low₂ E = low₂ E := lowUnion_eq_right_of_none L hE1
        have hc2 : low₂ E = some c := by rwa [← hcE]
        exact h₂.1 E c hc2 B hinter
  · intro E F hne hinter c hcE hcF
    cases hE1 : low₁ E with
    | some cE =>
        have huE : lowUnion L low₁ low₂ E = some cE := lowUnion_eq_left_of_some L hE1
        have hcE' : cE = c := Option.some.inj (huE.symm.trans hcE)
        cases hF1 : low₁ F with
        | some cF =>
            have huF : lowUnion L low₁ low₂ F = some cF := lowUnion_eq_left_of_some L hF1
            have hcF' : cF = c := Option.some.inj (huF.symm.trans hcF)
            subst cE
            subst cF
            exact (h₁.2 E F hne hinter c hE1) hF1
        | none =>
            have huF : lowUnion L low₁ low₂ F = low₂ F := lowUnion_eq_right_of_none L hF1
            have hF2some : (low₂ F).isSome := by
              have hf : low₂ F = some c := huF.symm.trans hcF
              rw [hf]
              rfl
            have hE1some : (low₁ E).isSome := by rw [hE1]; rfl
            exact False.elim ((hdisj E F hE1some hF2some) hinter)
    | none =>
        have huE : lowUnion L low₁ low₂ E = low₂ E := lowUnion_eq_right_of_none L hE1
        have hE2some : (low₂ E).isSome := by
          have he : low₂ E = some c := huE.symm.trans hcE
          rw [he]
          rfl
        cases hF1 : low₁ F with
        | some cF =>
            have huF : lowUnion L low₁ low₂ F = some cF := lowUnion_eq_left_of_some L hF1
            have hcF' : cF = c := Option.some.inj (huF.symm.trans hcF)
            have hF1some : (low₁ F).isSome := by rw [hF1]; rfl
            have hinter' : (F.1 ∩ E.1).Nonempty := by
              simpa [Finset.inter_comm] using hinter
            exact (hdisj F E hF1some hE2some) hinter'
        | none =>
            have huF : lowUnion L low₁ low₂ F = low₂ F := lowUnion_eq_right_of_none L hF1
            have hE2 : low₂ E = some c := huE.symm.trans hcE
            have hF2 : low₂ F = some c := huF.symm.trans hcF
            exact (h₂.2 E F hne hinter c hE2) hF2

#print axioms lowMatchingCertificate_lowUnion

end LowCertificateUnion
