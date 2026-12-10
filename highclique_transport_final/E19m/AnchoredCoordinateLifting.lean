import E19m.AnchoredReachability

/-!
Lifting canonical anchored saturation to the coordinate-independent `legalStepProp` used by
the high-level reachability skeleton.

The bitstream proves saturation only in each anchored representative's own coordinates.  This
file isolates the exact permutation-algebra step needed to use it when `legalStepProp` presents
the same state as `W.image e` in arbitrary coordinates.
-/

namespace E19AnchoredCoordinateLifting

/-- Canonical-coordinate one-step saturation.  Witness permutations include the identity case
of an already-listed direct child. -/
def canonicalStepProp {ι : Type*} (states : ι → Finset (Finset (Fin 13)))
    (Legal : Finset (Finset (Fin 13)) → Finset (Fin 13) → Prop) : Prop :=
  ∀ (i : ι) (B : Finset (Fin 13)),
    Legal (states i) B → B ∉ states i →
      ∃ (i' : ι) (σ : Fin 13 ≃ Fin 13),
        states i' = (insert B (states i)).image (Finset.map σ.toEmbedding)

theorem image_map_trans {n : ℕ} (W : Finset (Finset (Fin n)))
    (e σ : Fin n ≃ Fin n) :
    (W.image (Finset.map e.toEmbedding)).image (Finset.map σ.toEmbedding) =
      W.image (Finset.map (e.trans σ).toEmbedding) := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro A hA
  change Finset.map σ.toEmbedding (Finset.map e.toEmbedding A) =
    Finset.map (e.trans σ).toEmbedding A
  rw [Finset.map_map]
  rfl

/-- If canonical states are saturated and legality is permutation-invariant, then the stronger
coordinate-independent `legalStepProp` holds. -/
theorem legalStepProp_of_canonicalStepProp
    {ι : Type*} (states : ι → Finset (Finset (Fin 13)))
    (Legal : Finset (Finset (Fin 13)) → Finset (Fin 13) → Prop)
    (hinv : ∀ (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) (σ : Fin 13 ≃ Fin 13),
      Legal W B → Legal (W.image (Finset.map σ.toEmbedding)) (B.map σ.toEmbedding))
    (hsat : canonicalStepProp states Legal) :
    AnchoredInduction.legalStepProp states Legal := by
  intro i W e hstate B hlegal
  by_cases hBW : B ∈ W
  · refine ⟨i,e,?_⟩
    rw [Finset.insert_eq_of_mem hBW]
    exact hstate
  · have hlegalImg : Legal (W.image (Finset.map e.toEmbedding)) (B.map e.toEmbedding) :=
      hinv W B e hlegal
    have hlegalState : Legal (states i) (B.map e.toEmbedding) := by
      rwa [hstate]
    have hnotstate : B.map e.toEmbedding ∉ states i := by
      intro hx
      rw [hstate] at hx
      obtain ⟨Y,hY,hEq⟩ := Finset.mem_image.mp hx
      have : Y = B := (Finset.map_injective e.toEmbedding) hEq
      exact hBW (this ▸ hY)
    obtain ⟨i',σ,hstep⟩ := hsat i (B.map e.toEmbedding) hlegalState hnotstate
    refine ⟨i',e.trans σ,?_⟩
    rw [hstep]
    have hinsert : insert (B.map e.toEmbedding) (states i) =
        (insert B W).image (Finset.map e.toEmbedding) := by
      rw [hstate, Finset.image_insert]
    rw [hinsert, image_map_trans]

#print axioms legalStepProp_of_canonicalStepProp

end E19AnchoredCoordinateLifting
