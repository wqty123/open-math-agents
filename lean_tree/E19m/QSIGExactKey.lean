import E19m.InvariantSignatureDeletionGeneral
import E19m.QSIGInvariance

open Finset E19Atomic E19AtomicMask E19Sat
open E19InvariantSignatureDeletion E19QsigInvariance

namespace E19QSIGExactKey

abbrev Fam := Finset (Finset (Fin 13))

/-- Lexicographic exact-child key used by DVFC0006. -/
def qkey (W : Fam) (B : Finset (Fin 13)) : Lex (ℕ × ℕ) :=
  toLex (qprimary W B, qsec W B)

theorem qkey_img (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13)) :
    qkey (img e W) (B.map e.toEmbedding) = qkey W B := by
  unfold qkey
  rw [qprimary_img, qsec_img]

#print axioms qkey_img

/-- Exact-child qsig reachability, conditional only on the stream-validated scan step. -/
theorem qsig_exactchild_reach {ι : Type*} (states : ι → Fam)
    (hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → SigGood qkey W B →
      ∃ i' e', states i' = img e' (insert B W))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    ∀ H, E19WeightedDegreeDeletion.ValidFam H → ∃ i e, states i = img e H := by
  exact invariant_signature_maxdeletion_reach states qkey hstep hroot

#print axioms qsig_exactchild_reach

end E19QSIGExactKey
