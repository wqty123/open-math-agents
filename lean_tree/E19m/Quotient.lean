import E19m.E2E
import E19m.UnusedSym

/-!
Semantic bridge for proofcert v6/v7 representative-only saturation witnesses.

If a representative addition `A` is covered by the catalog and another candidate `B` is in the
same unused-vertex equivalence class, then the same catalog state also covers `B`, after composing
with the support-fixing permutation supplied by `exists_perm_insert_family_fixing`.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E

namespace E19Quotient

theorem img_refl (F : Fam) : img (Equiv.refl (Fin 13)) F = F := by
  simp only [img]
  conv_rhs => rw [← image_id (s := F)]
  apply image_congr
  intro A _
  ext x
  simp

theorem img_img (e f : Fin 13 ≃ Fin 13) (F : Fam) :
    img e (img f F) = img (f.trans e) F := by
  ext X
  simp only [img, mem_image]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rcases hY with ⟨Z, hZ, rfl⟩
    exact ⟨Z, hZ, by rw [Finset.map_map]; rfl⟩
  · rintro ⟨Z, hZ, rfl⟩
    exact ⟨Z.map f.toEmbedding, ⟨Z, hZ, rfl⟩, by rw [Finset.map_map]; rfl⟩

/-- Transport coverage of a representative addition `A` to every candidate `B` in its
unused-vertex equivalence class.  Here `W.biUnion id` is the exact support of the current
anchored family. -/
theorem transport_rep_step_unused {Z W : Fam} {A B : Finset (Fin 13)}
    {e1 : Fin 13 ≃ Fin 13}
    (hrep : Z = img e1 (insert A W))
    (hinter : A ∩ W.biUnion id = B ∩ W.biUnion id)
    (hcard : (A \ W.biUnion id).card = (B \ W.biUnion id).card) :
    ∃ e2 : Fin 13 ≃ Fin 13, Z = img e2 (insert B W) := by
  classical
  let S : Finset (Fin 13) := W.biUnion id
  have hWS : ∀ U ∈ W, U ⊆ S := by
    intro U hU x hx
    exact mem_biUnion.2 ⟨U, hU, hx⟩
  obtain ⟨σ, _hfix, _hmap, himg⟩ :=
    Erdos19.exists_perm_insert_family_fixing S A B W hinter hcard hWS
  change img σ (insert A W) = insert B W at himg
  refine ⟨σ.symm.trans e1, ?_⟩
  have hX : insert A W = img σ.symm (insert B W) := by
    calc
      insert A W = img σ.symm (img σ (insert A W)) := (img_symm_img σ (insert A W)).symm
      _ = img σ.symm (insert B W) := by rw [himg]
  rw [hrep, hX]
  exact img_img e1 σ.symm (insert B W)

/-- Direct-child version: if the representative insertion is itself exactly a catalog state `Z`,
then every same-class candidate insertion is represented by the same `Z` up to relabeling. -/
theorem transport_rep_state_unused {Z W : Fam} {A B : Finset (Fin 13)}
    (hrep : Z = insert A W)
    (hinter : A ∩ W.biUnion id = B ∩ W.biUnion id)
    (hcard : (A \ W.biUnion id).card = (B \ W.biUnion id).card) :
    ∃ e2 : Fin 13 ≃ Fin 13, Z = img e2 (insert B W) := by
  have hrep' : Z = img (Equiv.refl (Fin 13)) (insert A W) := by
    rw [hrep, img_refl]
  obtain ⟨e2, h⟩ := transport_rep_step_unused (Z := Z) (W := W) (A := A) (B := B)
    (e1 := Equiv.refl (Fin 13)) hrep' hinter hcard
  exact ⟨e2, h⟩

end E19Quotient
