import E19m.MaxDeletionWeighted

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19WeightedGoodIso

open E19WeightedDegreeDeletion

abbrev Fam := Finset (Finset (Fin 13))

theorem deg_eq_sum (W : Fam) (x : Fin 13) :
    deg W x = ∑ U ∈ W, (if x ∈ U then 1 else 0) := by
  unfold deg
  rw [Finset.card_filter]

theorem deg_img (e : Fin 13 ≃ Fin 13) (W : Fam) (x : Fin 13) :
    deg (img e W) x = deg W (e.symm x) := by
  rw [deg_eq_sum, deg_eq_sum]
  unfold img
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro U hU
    by_cases hx : e.symm x ∈ U <;> simp [hx]
  · intro a ha b hb h
    exact Finset.map_injective _ h

theorem sig_img (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13)) :
    sig (img e W) (B.map e.toEmbedding) = sig W B := by
  unfold sig
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x hx
  rw [deg_img]
  simp

theorem sigW_img (weight : ℕ → ℕ) (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13)) :
    sigW weight (img e W) (B.map e.toEmbedding) = sigW weight W B := by
  unfold sigW
  rw [sig_img, Finset.card_map]

theorem maxSigW_img (weight : ℕ → ℕ) (e : Fin 13 ≃ Fin 13) (W : Fam) :
    maxSigW weight (img e W) = maxSigW weight W := by
  unfold maxSigW img
  rw [Finset.sup_image]
  apply Finset.sup_congr rfl
  intro U hU
  exact sigW_img weight e W U

theorem map_inter_nonempty (e : Fin 13 ≃ Fin 13) (u B : Finset (Fin 13)) :
    ((u.map e.toEmbedding) ∩ (B.map e.toEmbedding)).Nonempty ↔ (u ∩ B).Nonempty := by
  rw [← Finset.map_inter]
  constructor
  · intro h
    rcases h with ⟨x,hx⟩
    exact ⟨e.symm x, by simpa using hx⟩
  · intro h
    rcases h with ⟨x,hx⟩
    exact ⟨e x, by simpa using hx⟩

theorem hitCountW_pos_img (weight : ℕ → ℕ) (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13)) :
    0 < hitCountW weight (img e W) (B.map e.toEmbedding) ↔ 0 < hitCountW weight W B := by
  rw [hitCountW_pos weight, hitCountW_pos weight]
  constructor
  · rintro ⟨u', hu', hsig, hmeet⟩
    obtain ⟨u, huW, rfl⟩ := Finset.mem_image.mp hu'
    refine ⟨u, huW, ?_, ?_⟩
    · rw [maxSigW_img] at hsig
      rw [sigW_img] at hsig
      exact hsig
    · exact (map_inter_nonempty e u B).mp hmeet
  · rintro ⟨u, huW, hsig, hmeet⟩
    refine ⟨u.map e.toEmbedding, Finset.mem_image_of_mem _ huW, ?_, ?_⟩
    · rw [maxSigW_img, sigW_img]
      exact hsig
    · exact (map_inter_nonempty e u B).mpr hmeet

theorem degFilterW_img (weight : ℕ → ℕ) (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13))
    (h : DegFilterW weight W B) :
    DegFilterW weight (img e W) (B.map e.toEmbedding) := by
  unfold DegFilterW hitBonusW at h ⊢
  rw [maxSigW_img]
  have hmin : min 1 (hitCountW weight (img e W) (B.map e.toEmbedding)) =
      min 1 (hitCountW weight W B) := by
    by_cases hz : hitCountW weight W B = 0
    · have hn : ¬0 < hitCountW weight W B := by omega
      have hn' : ¬0 < hitCountW weight (img e W) (B.map e.toEmbedding) := by
        intro hp; exact hn ((hitCountW_pos_img weight e W B).mp hp)
      omega
    · have hzpos : 0 < hitCountW weight W B := by omega
      have hp := (hitCountW_pos_img weight e W B).mpr hzpos
      omega
  rw [hmin]
  have himg : insert (B.map e.toEmbedding) (img e W) = img e (insert B W) := by
    unfold img
    rw [Finset.image_insert]
  rw [himg, sigW_img]
  exact h

#print axioms degFilterW_img

end E19WeightedGoodIso

namespace E19WeightedGoodIso

open E19WeightedDegreeDeletion

theorem degGoodW_img (weight : ℕ → ℕ) (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13))
    (h : DegGoodW weight W B) :
    DegGoodW weight (img e W) (B.map e.toEmbedding) := by
  exact ⟨legal_img h.1, degFilterW_img weight e W B h.2⟩

#print axioms degGoodW_img

end E19WeightedGoodIso
