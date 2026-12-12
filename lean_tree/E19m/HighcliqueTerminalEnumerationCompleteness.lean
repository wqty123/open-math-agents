import E19m.HighcliqueAbstractStates

/-!
Terminal enumeration completeness for abstract feasible anchored families.

Although the abstract state type is large, its terminal states are not semantically wider than
anchored saturation: if a terminal feasible family is anchored at a representative core, then
after pulling back along the anchor permutation it contains that canonical core exactly, and
every remaining block is legal against every prefix of the family.  Thus any ordering of the
remaining blocks is a valid anchored enumeration path.  This is the semantic completeness fact
that finite terminal certificates may rely on.
-/

namespace E19HighcliqueTerminalEnumerationCompleteness

open Finset
open E19HighcliqueAbstractStates
open E19HighcliqueLegality
open E19HighcliqueCensusTransport
open E19TerminalColoringBridge

/-- In a terminal feasible family, every not-yet-included block is legal against every prefix.
This is exactly the ordering freedom needed for exhaustive anchored enumeration. -/
theorem legalHighclique_of_terminalFeasible_prefix
    (W0 : Finset (Finset (Fin 13))) (T : ℕ)
    (hfeas : FeasibleHighcliqueFamily T W0)
    (hsupport : (familySupport W0).card = T)
    (P : Finset (Finset (Fin 13))) (hP : P ⊆ W0)
    (B : Finset (Fin 13)) (hB : B ∈ W0) (hBP : B ∉ P) :
    LegalHighclique T P B := by
  rcases hfeas with ⟨hsize,hlin,hcost,hsup⟩
  exact legalHighclique_of_large_prefix W0 T hsize hcost hsupport hlin P hP B hB hBP

/-- Pulling an anchor back along its vertex permutation makes the canonical representative core
an exact subset of the pulled-back family. -/
theorem coreCanonical_subset_image_symm_of_anchor
    (W0 : Finset (Finset (Fin 13))) (ci : Fin 15) (f : Fin 13 ≃ Fin 13)
    (hanchor : (coreCanonicalFamily ci).image (Finset.map f.toEmbedding) ⊆ W0) :
    coreCanonicalFamily ci ⊆ W0.image (Finset.map f.symm.toEmbedding) := by
  intro X hX
  have hfX : X.map f.toEmbedding ∈ (coreCanonicalFamily ci).image (Finset.map f.toEmbedding) :=
    Finset.mem_image_of_mem _ hX
  have hW : X.map f.toEmbedding ∈ W0 := hanchor hfX
  apply Finset.mem_image.mpr
  refine ⟨X.map f.toEmbedding, hW, ?_⟩
  ext x
  simp

/-- Feasibility is invariant forward under a vertex permutation. -/
theorem feasible_image_perm
    (T : ℕ) (W0 : Finset (Finset (Fin 13))) (f : Fin 13 ≃ Fin 13)
    (hfeas : FeasibleHighcliqueFamily T W0) :
    FeasibleHighcliqueFamily T (W0.image (Finset.map f.toEmbedding)) := by
  let Wpre := W0.image (Finset.map f.toEmbedding)
  have hround : (Wpre.image (Finset.map f.symm.toEmbedding)) = W0 := by
    dsimp [Wpre]
    exact image_map_symm_left W0 f
  exact feasible_of_image_eq_feasible T Wpre W0 f.symm hround.symm
    (by simpa [Wpre] using hfeas)

/-- Canonical-coordinate normal form of a terminal anchored family: after pulling back along
the anchor permutation, the family is feasible, has exact support `T`, contains the canonical
core, and every extension ordering is legal. -/
theorem terminal_anchor_canonical_enumeration_ready
    (W0 : Finset (Finset (Fin 13))) (T : ℕ)
    (hfeas : FeasibleHighcliqueFamily T W0)
    (hsupport : (familySupport W0).card = T)
    (ci : Fin 15) (f : Fin 13 ≃ Fin 13)
    (hanchor : (coreCanonicalFamily ci).image (Finset.map f.toEmbedding) ⊆ W0) :
    let Wc := W0.image (Finset.map f.symm.toEmbedding)
    FeasibleHighcliqueFamily T Wc ∧
    (familySupport Wc).card = T ∧
    coreCanonicalFamily ci ⊆ Wc ∧
    ∀ P : Finset (Finset (Fin 13)), P ⊆ Wc →
      ∀ B : Finset (Fin 13), B ∈ Wc → B ∉ P → LegalHighclique T P B := by
  let Wc := W0.image (Finset.map f.symm.toEmbedding)
  have hfeasc : FeasibleHighcliqueFamily T Wc := by
    dsimp [Wc]
    exact feasible_image_perm T W0 f.symm hfeas
  have hsupc : (familySupport Wc).card = T := by
    dsimp [Wc]
    rw [familySupport_card_image_perm]
    exact hsupport
  have hcorec : coreCanonicalFamily ci ⊆ Wc := by
    dsimp [Wc]
    exact coreCanonical_subset_image_symm_of_anchor W0 ci f hanchor
  refine ⟨hfeasc,hsupc,hcorec,?_⟩
  intro P hP B hB hBP
  exact legalHighclique_of_terminalFeasible_prefix Wc T hfeasc hsupc P hP B hB hBP


/-- Canonical terminal certificates are sufficient for all abstract anchored terminal states.
After pulling an arbitrary anchor back to canonical coordinates, applying the canonical terminal
theorem, and transporting the colouring forward again, the universal terminal obligation of
`HighcliqueAbstractStates` remains only on families containing an exact canonical core. -/
theorem terminalCertificateColoring_abstract_of_canonical
    (T : ℕ)
    (hcanonical : ∀ ci : Fin 15, ∀ W : Finset (Finset (Fin 13)),
      coreCanonicalFamily ci ⊆ W →
      FeasibleHighcliqueFamily T W →
      (familySupport W).card = T →
      TerminalCertificateColoring W)
    (i : AbstractHighcliqueState T)
    (hsupport : ((abstractStates T i).biUnion id).card = T) :
    TerminalCertificateColoring (abstractStates T i) := by
  let W0 := abstractStates T i
  have hfeas : FeasibleHighcliqueFamily T W0 := i.2.1
  obtain ⟨ci,f,hanchor⟩ := i.2.2
  have hready := terminal_anchor_canonical_enumeration_ready W0 T hfeas hsupport ci f hanchor
  let Wc := W0.image (Finset.map f.symm.toEmbedding)
  have hcolc : TerminalCertificateColoring Wc :=
    hcanonical ci Wc hready.2.2.1 hready.1 hready.2.1
  have hforward : TerminalCertificateColoring (Wc.image (Finset.map f.toEmbedding)) :=
    terminalCertificateColoring_image_of_source Wc f hcolc
  have hround : Wc.image (Finset.map f.toEmbedding) = W0 := by
    dsimp [Wc]
    have h := image_map_symm_left W0 f.symm
    simpa using h
  rwa [hround] at hforward

#print axioms terminalCertificateColoring_abstract_of_canonical

#print axioms terminal_anchor_canonical_enumeration_ready
#print axioms legalHighclique_of_terminalFeasible_prefix

end E19HighcliqueTerminalEnumerationCompleteness
