import E19m.SICompletableDense

open Finset E19Atomic E19AtomicMask E19Sat
open E19InvariantSignatureDeletion E19SICompletableDense

namespace E19SICompletableReach

abbrev Fam := Finset (Finset (Fin 13))

/-- Forward reference-edge transport with the exact semantic-completability side
condition needed for dead-branch pruning. -/
theorem hstep_of_forward_reference_edges_completable {ι : Type*}
    (states : ι → Fam)
    (hscan : ∀ i B, SigGood E19SIExactKey.sikey (states i) B →
      E19SIScanStepInterface.CompletableDense (insert B (states i)) →
      ∃ j π, states j = img π (insert B (states i))) :
    ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → SigGood E19SIExactKey.sikey W B →
      E19SIScanStepInterface.CompletableDense (insert B W) →
      ∃ j e', states j = img e' (insert B W) := by
  intro i e W B hi hgood hcomp
  let B' := B.map e.toEmbedding
  have hg' : SigGood E19SIExactKey.sikey (states i) B' := by
    rw [hi]
    exact sigGood_img E19SIExactKey.sikey E19SIExactKey.sikey_img e W B hgood
  have hcimg : E19SIScanStepInterface.CompletableDense (img e (insert B W)) :=
    (completableDense_img_iff e (insert B W)).mpr hcomp
  have hc' : E19SIScanStepInterface.CompletableDense (insert B' (states i)) := by
    rw [hi]
    rw [← E19ReferenceEdgeTransport.img_insert]
    exact hcimg
  obtain ⟨j, π, hedge⟩ := hscan i B' hg' hc'
  refine ⟨j, e.trans π, ?_⟩
  rw [hedge, hi]
  rw [show insert B' (img e W) = img e (insert B W) by rw [E19ReferenceEdgeTransport.img_insert]]
  rw [E19ReferenceEdgeTransport.img_comp e π]

/-- Exact-child representative reachability for completable families.  Unlike the
unconditional scan contract, the transition oracle is only required when the
labeled insertion is semantically completable to a dense target.  This is exactly
the invariant available along maximum-deletion paths. -/
theorem si_exactchild_reach_completable {ι : Type*} (states : ι → Fam)
    (hscan : ∀ i B, SigGood E19SIExactKey.sikey (states i) B →
      E19SIScanStepInterface.CompletableDense (insert B (states i)) →
      ∃ j π, states j = img π (insert B (states i)))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    ∀ H, E19SIScanStepInterface.CompletableDense H → ∃ i e, states i = img e H := by
  let Good : Fam → Finset (Fin 13) → Prop := fun W B =>
    SigGood E19SIExactKey.sikey W B ∧
      E19SIScanStepInterface.CompletableDense (insert B W)
  exact E19MaxDeletion.reach_family_maxdeletion states Good (SigMax E19SIExactKey.sikey)
    E19SIScanStepInterface.CompletableDense
    (fun i e W B hi hg =>
      hstep_of_forward_reference_edges_completable states hscan i e W B hi hg.1 hg.2)
    (fun H e hcomp he hmax => by
      constructor
      · exact sigdelete_good E19SIExactKey.sikey
          (validFam_of_completableDense hcomp) he hmax
      · rw [Finset.insert_erase he]
        exact hcomp)
    (exists_sigmax E19SIExactKey.sikey)
    (fun H e hcomp he => completableDense_erase H e hcomp)
    (i0 := i0) (e0 := e0) hroot

/-- Dense targets are trivially completable by themselves, so the completable
reachability theorem is sufficient for the final dense-H4 reduction. -/
theorem si_exactchild_reach_dense {ι : Type*} (states : ι → Fam)
    (hscan : ∀ i B, SigGood E19SIExactKey.sikey (states i) B →
      E19SIScanStepInterface.CompletableDense (insert B (states i)) →
      ∃ j π, states j = img π (insert B (states i)))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    ∀ H, SAT2023EFLInterface.DenseBiglineInput H → ∃ i e, states i = img e H := by
  intro H hH
  exact si_exactchild_reach_completable states hscan (i0 := i0) (e0 := e0) hroot H
    ⟨H, Finset.Subset.refl H, hH⟩

#print axioms hstep_of_forward_reference_edges_completable
#print axioms si_exactchild_reach_completable
#print axioms si_exactchild_reach_dense

end E19SICompletableReach
