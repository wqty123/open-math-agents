import E19m.InvariantSignatureDeletionGeneral
import E19m.QSIGInvariance

open Finset E19Atomic E19AtomicMask E19Sat
open E19InvariantSignatureDeletion

namespace E19SIExactKey

abbrev Fam := Finset (Finset (Fin 13))

/-- Number of other lines intersecting `B`.  This sum form is convenient for
permutation transport; because families are linear, the summands are only zero
or one anyway. -/
def icnt (W : Fam) (B : Finset (Fin 13)) : ℕ :=
  ∑ u ∈ W, if u ≠ B ∧ (u ∩ B).Nonempty then 1 else 0

theorem icnt_img (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13)) :
    icnt (img e W) (B.map e.toEmbedding) = icnt W B := by
  unfold icnt img
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro U hU
    have hne : (U.map e.toEmbedding ≠ B.map e.toEmbedding) ↔ U ≠ B := by
      constructor
      · intro hne hEq
        apply hne
        rw [hEq]
      · intro hne hEq
        exact hne (Finset.map_injective e.toEmbedding hEq)
    have hmeet := E19WeightedGoodIso.map_inter_nonempty e U B
    by_cases hcond : U ≠ B ∧ (U ∩ B).Nonempty
    · have hcond' : U.map e.toEmbedding ≠ B.map e.toEmbedding ∧
          ((U.map e.toEmbedding) ∩ (B.map e.toEmbedding)).Nonempty := by
        exact ⟨hne.mpr hcond.1, hmeet.mpr hcond.2⟩
      rw [if_pos hcond', if_pos hcond]
    · have hcond' : ¬(U.map e.toEmbedding ≠ B.map e.toEmbedding ∧
          ((U.map e.toEmbedding) ∩ (B.map e.toEmbedding)).Nonempty) := by
        intro hc
        exact hcond ⟨hne.mp hc.1, hmeet.mp hc.2⟩
      rw [if_neg hcond', if_neg hcond]
  · intro a ha b hb h
    exact Finset.map_injective _ h

/-- Lexicographic size-first/intersection-count exact-child key. -/
def sikey (W : Fam) (B : Finset (Fin 13)) : Lex (ℕ × ℕ) :=
  toLex (B.card, icnt W B)

theorem sikey_img (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13)) :
    sikey (img e W) (B.map e.toEmbedding) = sikey W B := by
  unfold sikey
  rw [Finset.card_map, icnt_img]

#print axioms icnt_img
#print axioms sikey_img

/-- Exact-child size/intersection reachability, conditional only on the
stream-validated scan step. -/
theorem si_exactchild_reach {ι : Type*} (states : ι → Fam)
    (hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → SigGood sikey W B →
      ∃ i' e', states i' = img e' (insert B W))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    ∀ H, E19WeightedDegreeDeletion.ValidFam H → ∃ i e, states i = img e H := by
  exact invariant_signature_maxdeletion_reach states sikey hstep hroot

#print axioms si_exactchild_reach

end E19SIExactKey
