import E19m.MaxDeletionWeighted

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19InvariantSignatureDeletion

abbrev Fam := Finset (Finset (Fin 13))

/-- A numeric signature key may be a packed tuple/hash.  Completeness only needs
that the scan and the deletion rule use the same total order on this key. -/
def SigMax {α : Type*} [LinearOrder α] (sig : Fam → Finset (Fin 13) → α) (H : Fam) (e : Finset (Fin 13)) : Prop :=
  ∀ u ∈ H, sig H u ≤ sig H e

/-- The simplified scan predicate: a legal candidate is accepted exactly when it
attains maximal signature inside the child family. -/
def SigGood {α : Type*} [LinearOrder α] (sig : Fam → Finset (Fin 13) → α) (W : Fam) (e : Finset (Fin 13)) : Prop :=
  E19Sat.Legal W e ∧ SigMax sig (insert e W) e

theorem exists_sigmax {α : Type*} [LinearOrder α] (sig : Fam → Finset (Fin 13) → α) (H : Fam) (hne : H.Nonempty) :
    ∃ e ∈ H, SigMax sig H e := by
  simpa [SigMax] using Finset.exists_max_image H (fun e => sig H e) hne

theorem sigdelete_good {α : Type*} [LinearOrder α] (sig : Fam → Finset (Fin 13) → α) {H : Fam} {e : Finset (Fin 13)}
    (hV : E19WeightedDegreeDeletion.ValidFam H) (heH : e ∈ H) (hmax : SigMax sig H e) :
    SigGood sig (H.erase e) e := by
  refine ⟨E19WeightedDegreeDeletion.degdelete_legal hV heH, ?_⟩
  intro u hu
  have hinsert : insert e (H.erase e) = H := Finset.insert_erase heH
  rw [hinsert] at hu
  rw [hinsert]
  exact hmax u hu

/-- Canonicalization-free completeness for any invariant-signature tied-max scan.
No endpoint hitmax arithmetic is needed: deletion maximality is exactly the scan
acceptance predicate in the child. -/
theorem invariant_signature_maxdeletion_reach {ι : Type*} {α : Type*} [LinearOrder α] (states : ι → Fam)
    (sig : Fam → Finset (Fin 13) → α)
    (hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → SigGood sig W B →
      ∃ i' e', states i' = img e' (insert B W))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    ∀ H, E19WeightedDegreeDeletion.ValidFam H → ∃ i e, states i = img e H := by
  exact E19MaxDeletion.reach_family_maxdeletion states (SigGood sig) (SigMax sig)
    E19WeightedDegreeDeletion.ValidFam hstep
    (fun H e hV he hmax => sigdelete_good sig hV he hmax)
    (exists_sigmax sig)
    (fun H e hV he => E19WeightedDegreeDeletion.validFam_erase hV he)
    (i0 := i0) (e0 := e0) hroot

/-- Permutation invariance of the tied-max scan predicate, conditional on exact
invariance of the numeric signature key.  This is the missing concrete obligation
for any proposed degree-neighbourhood/hash signature. -/
theorem sigGood_img {α : Type*} [LinearOrder α] (sig : Fam → Finset (Fin 13) → α)
    (hsig : ∀ (e : Fin 13 ≃ Fin 13) W B,
      sig (img e W) (B.map e.toEmbedding) = sig W B)
    (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13))
    (h : SigGood sig W B) :
    SigGood sig (img e W) (B.map e.toEmbedding) := by
  constructor
  · exact E19Sat.legal_img h.1
  · intro u hu
    have himg : insert (B.map e.toEmbedding) (img e W) = img e (insert B W) := by
      unfold img
      rw [← Finset.image_insert]
    rw [himg] at hu
    obtain ⟨u0,hu0,rfl⟩ := Finset.mem_image.mp hu
    rw [himg]
    rw [hsig e (insert B W) u0, hsig e (insert B W) B]
    exact h.2 u0 hu0

#print axioms invariant_signature_maxdeletion_reach
#print axioms sigGood_img

end E19InvariantSignatureDeletion
