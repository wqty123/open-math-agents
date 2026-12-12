import E19m.ReferenceCertCore

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19ReferenceEdgeTransport

abbrev Fam := Finset (Finset (Fin 13))

theorem img_insert (e : Fin 13 ≃ Fin 13) (W : Fam) (B : Finset (Fin 13)) :
    img e (insert B W) = insert (B.map e.toEmbedding) (img e W) := by
  unfold img
  rw [Finset.image_insert]

theorem img_comp (a b : Fin 13 ≃ Fin 13) (W : Fam) :
    img b (img a W) = img (a.trans b) W := by
  unfold img
  rw [Finset.image_image]
  apply Finset.image_congr
  intro A hA
  change (A.map a.toEmbedding).map b.toEmbedding = A.map (a.trans b).toEmbedding
  rw [Finset.map_map]
  rfl

theorem img_symm_img' (π : Fin 13 ≃ Fin 13) (W : Fam) :
    img π.symm (img π W) = W := by
  rw [img_comp π π.symm]
  rw [Equiv.self_trans_symm]
  unfold img
  conv_rhs => rw [← Finset.image_id (s := W)]
  apply Finset.image_congr
  intro A hA
  ext x
  simp

/-- Semantic transport of one scanned/reference edge.

`hscan` is the representative-level scan fact: whenever a candidate is accepted at
`states i`, the stream contains either a definition edge or a reference edge whose
permutation transports the referenced child representative exactly to the labeled child.

The conclusion is precisely the `hstep` premise used by max-deletion reachability,
with no canonicalization or label-dependent ordering in the semantics. -/
theorem hstep_of_reference_edges {ι : Type*}
    (states : ι → Fam)
    (Good : Fam → Finset (Fin 13) → Prop)
    (hgood_img : ∀ (e : Fin 13 ≃ Fin 13) W B,
      Good W B → Good (img e W) (B.map e.toEmbedding))
    (hscan : ∀ i B, Good (states i) B →
      ∃ j π, img π (states j) = insert B (states i)) :
    ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → Good W B →
      ∃ j e', states j = img e' (insert B W) := by
  intro i e W B hi hgood
  let B' := B.map e.toEmbedding
  have hg' : Good (states i) B' := by
    rw [hi]
    exact hgood_img e W B hgood
  obtain ⟨j, π, hedge⟩ := hscan i B' hg'
  refine ⟨j, e.trans π.symm, ?_⟩
  calc
    states j = img π.symm (img π (states j)) := by
      rw [img_symm_img']
    _ = img π.symm (img e (insert B W)) := by
      rw [hedge, hi]
      rw [show insert B' (img e W) = img e (insert B W) by
        rw [img_insert]]
    _ = img (e.trans π.symm) (insert B W) := by
      rw [img_comp e π.symm]

#print axioms hstep_of_reference_edges

/-- Same transport theorem in the exact DVFEC record orientation.

DVFEC stores a permutation `π` with `states j = img π ext`, where `ext` is the
labeled extension produced while scanning the parent representative.  This avoids
an extra inverse in the extracted step soundness theorem. -/
theorem hstep_of_forward_reference_edges {ι : Type*}
    (states : ι → Fam)
    (Good : Fam → Finset (Fin 13) → Prop)
    (hgood_img : ∀ (e : Fin 13 ≃ Fin 13) W B,
      Good W B → Good (img e W) (B.map e.toEmbedding))
    (hscan : ∀ i B, Good (states i) B →
      ∃ j π, states j = img π (insert B (states i))) :
    ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → Good W B →
      ∃ j e', states j = img e' (insert B W) := by
  intro i e W B hi hgood
  let B' := B.map e.toEmbedding
  have hg' : Good (states i) B' := by
    rw [hi]
    exact hgood_img e W B hgood
  obtain ⟨j, π, hedge⟩ := hscan i B' hg'
  refine ⟨j, e.trans π, ?_⟩
  rw [hedge, hi]
  rw [show insert B' (img e W) = img e (insert B W) by rw [img_insert]]
  rw [img_comp e π]

#print axioms hstep_of_forward_reference_edges


end E19ReferenceEdgeTransport
