import E19m.QSIGExactKey
import E19m.ReferenceEdgeTransport

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19QSIGDVFECCorrectness

abbrev Fam := Finset (Finset (Fin 13))

/-- Full mathematical reduction for the DVFC0006 exact-child qsig stream.

If the byte-stream validator establishes the representative-level scan fact `hscan`,
then every valid family is represented up to isomorphism by a certified state.
No canonicalization correctness is assumed anywhere in this theorem. -/
theorem qsig_dvfec_reach {ι : Type*} (states : ι → Fam)
    (hscan : ∀ i B, E19InvariantSignatureDeletion.SigGood E19QSIGExactKey.qkey (states i) B →
      ∃ j π, states j = img π (insert B (states i)))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    ∀ H, E19WeightedDegreeDeletion.ValidFam H → ∃ i e, states i = img e H := by
  have hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → E19InvariantSignatureDeletion.SigGood E19QSIGExactKey.qkey W B →
      ∃ j e', states j = img e' (insert B W) :=
    E19ReferenceEdgeTransport.hstep_of_forward_reference_edges states
      (E19InvariantSignatureDeletion.SigGood E19QSIGExactKey.qkey)
      (fun e W B h => E19InvariantSignatureDeletion.sigGood_img E19QSIGExactKey.qkey
        E19QSIGExactKey.qkey_img e W B h)
      hscan
  exact E19InvariantSignatureDeletion.invariant_signature_maxdeletion_reach states
    E19QSIGExactKey.qkey hstep hroot

#print axioms qsig_dvfec_reach

end E19QSIGDVFECCorrectness
