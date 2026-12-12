import E19m.CoreRepresentativeIndex

/-!
Primal vertex transport from an arbitrary geometric six-block core to one of the fifteen
anchored representative cores, assuming the finite padding classification has already produced
its permutation/representative witness.
-/

namespace E19CoreRepresentativeTransport

open E19CliqueCoreRepresentatives
open E19DesignAutomorphismTransport
open E19CoreRepresentativeIndex

theorem exists_core_representative_transport_of_padding_witness
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ) (perm rep : List ℕ)
    (hlinA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).card ≤ 1)
    (hincA : incTypes A = E19PaddingClassify.designFinset ty)
    (hperm : List.Perm perm canonical6)
    (hauto : List.Perm ((E19PaddingClassify.designOf ty).map
      (E19PaddingClassify.imageMask perm)) (E19PaddingClassify.designOf ty))
    (hact : E19PaddingClassify.actPad (privateCountList A) perm = rep)
    (hmem : rep ∈ E19PaddingClassify.repsOf ty) :
    ∃ ci : Fin 15, ∃ σ : Fin 13 ≃ Fin 13,
      ∀ j : Fin 6,
        (coreCanonicalBlocks ci j).map σ.toEmbedding =
          A ((equivOfNatPerm perm hperm).symm j) := by
  let e : Fin 6 ≃ Fin 6 := equivOfNatPerm perm hperm
  let B : Fin 6 → Finset (Fin 13) := fun j => A (e.symm j)
  let ci : Fin 15 := coreIndexOfTypeRep ty rep
  have hci := coreIndexOfTypeRep_correct ty rep hmem
  have htyci : coreTy ci.1 = ty := hci.1
  have hpadci : coreRepPad ci.1 = rep := hci.2

  have hincB : incTypes B = E19PaddingClassify.designFinset ty := by
    change incTypes (fun j => A ((equivOfNatPerm perm hperm).symm j)) =
      E19PaddingClassify.designFinset ty
    exact incTypes_reindexed_eq_designFinset_of_auto A ty perm hperm hauto hincA

  have hrepinc := core_reordered_incTypes_match ci
  rw [htyci, child_designFinset_eq_parent_of_mem ty rep hmem] at hrepinc
  have htypes : incTypes (coreCanonicalBlocks ci) = incTypes B :=
    hrepinc.trans hincB.symm

  have hpcB : privateCountList B = rep := by
    have hactre := actPad_privateCountList_eq_reindex A perm hperm
    change E19PaddingClassify.actPad (privateCountList A) perm = privateCountList B at hactre
    exact hactre.symm.trans hact

  have hreppad := core_reordered_private_padding_match ci
  rw [hpadci] at hreppad
  have hprivate_list : privateCountList (coreCanonicalBlocks ci) = privateCountList B :=
    hreppad.trans hpcB.symm

  have hprivate : ∀ i : Fin 6,
      (privateVertices (coreCanonicalBlocks ci) i).card = (privateVertices B i).card := by
    intro i
    have hget := congrArg (fun l => l.getD i.val 0) hprivate_list
    rw [getD_privateCountList_val_eq, getD_privateCountList_val_eq] at hget
    exact hget

  have hinp : ∀ i j : Fin 6, i ≠ j → ((B i) ∩ (B j)).card ≤ 1 := by
    intro i j hij
    change ((A (e.symm i)) ∩ (A (e.symm j))).card ≤ 1
    apply hlinA
    intro hs
    apply hij
    exact e.symm.injective hs

  obtain ⟨σ,hσ⟩ := E19IncidencePBD.exists_perm_transport_blocks_of_core_data
    (coreCanonicalBlocks ci) B
    (core_canonical_blocks_linear ci) hinp htypes hprivate
  exact ⟨ci, σ, hσ⟩

end E19CoreRepresentativeTransport
