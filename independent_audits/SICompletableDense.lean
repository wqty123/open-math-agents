import E19m.SIScanStepInterface
import E19m.TerminalColoringBridge
import E19m.SIFinalReduction

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19SICompletableDense

abbrev Fam := Finset (Finset (Fin 13))

/-- Arithmetic big-line validity is hereditary under arbitrary subfamilies, not only
under single-line erasure. -/
theorem validFam_subset {F C : Fam} (hsub : F ⊆ C)
    (hC : E19WeightedDegreeDeletion.ValidFam C) :
    E19WeightedDegreeDeletion.ValidFam F := by
  obtain ⟨hsize, hlin, hcost⟩ := hC
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    exact hsize u (hsub hu)
  · intro u hu v hv hne
    exact hlin u (hsub hu) v (hsub hv) hne
  · have hle : costF F ≤ costF C := by
      unfold costF
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro x hxC hxF
      exact Nat.zero_le _
    exact le_trans hle hcost

/-- The cost field of `DenseBiglineInput` is exactly the scan `ValidFam` cost once
line sizes are in `3..5`. -/
theorem validFam_of_denseBiglineInput {C : Fam}
    (hC : SAT2023EFLInterface.DenseBiglineInput C) :
    E19WeightedDegreeDeletion.ValidFam C := by
  obtain ⟨hsize, hlin, hm6, hm11, hsupport, hcost⟩ := hC
  refine ⟨hsize, hlin, ?_⟩
  rw [E19SIFinalReduction.costF_eq_biglineCost_of_size35 C hsize]
  exact hcost

/-- Key missing scan bridge: semantic completability implies the arithmetic validity
conditions actually enforced by the SICM scan. -/
theorem validFam_of_completableDense {F : Fam}
    (h : E19SIScanStepInterface.CompletableDense F) :
    E19WeightedDegreeDeletion.ValidFam F := by
  rcases h with ⟨C, hsub, hd⟩
  exact validFam_subset hsub (validFam_of_denseBiglineInput hd)

/-- Exact dense completability is hereditary under erasure: the original completion
still witnesses every erased prefix. -/
theorem completableDense_erase (H : Fam) (x : Finset (Fin 13))
    (h : E19SIScanStepInterface.CompletableDense H) :
    E19SIScanStepInterface.CompletableDense (H.erase x) := by
  rcases h with ⟨C, hsub, hd⟩
  refine ⟨C, ?_, hd⟩
  intro u hu
  exact hsub (Finset.mem_of_mem_erase hu)

/-- Cost of big lines is invariant under vertex permutations. -/
theorem biglineCost_img (e : Fin 13 ≃ Fin 13) (W : Fam) :
    SAT2023EFLInterface.biglineCost (img e W) = SAT2023EFLInterface.biglineCost W := by
  unfold SAT2023EFLInterface.biglineCost img
  rw [Finset.sum_image (fun x _ y _ h => Finset.map_injective _ h)]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.card_map]

/-- The full dense-target input constraints are invariant under vertex permutations. -/
theorem denseBiglineInput_img (e : Fin 13 ≃ Fin 13) {C : Fam}
    (hC : SAT2023EFLInterface.DenseBiglineInput C) :
    SAT2023EFLInterface.DenseBiglineInput (img e C) := by
  obtain ⟨hsize, hlin, hm6, hm11, hsupport, hcost⟩ := hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.card_map]
    exact hsize u0 hu0
  · intro u hu v hv hne
    obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.mp hv
    have hne0 : u0 ≠ v0 := by
      intro hEq
      apply hne
      rw [hEq]
    rw [← Finset.map_inter, Finset.card_map]
    exact hlin u0 hu0 v0 hv0 hne0
  · have hcard : (img e C).card = C.card :=
      Finset.card_image_of_injective C (Finset.map_injective e.toEmbedding)
    rw [hcard]
    exact hm6
  · have hcard : (img e C).card = C.card :=
      Finset.card_image_of_injective C (Finset.map_injective e.toEmbedding)
    rw [hcard]
    exact hm11
  · rw [E19TerminalColoringBridge.card_support_image_perm]
    exact hsupport
  · rw [biglineCost_img]
    exact hcost

theorem denseBiglineInput_img_iff (e : Fin 13 ≃ Fin 13) (C : Fam) :
    SAT2023EFLInterface.DenseBiglineInput (img e C) ↔
      SAT2023EFLInterface.DenseBiglineInput C := by
  constructor
  · intro h
    have hback := denseBiglineInput_img e.symm h
    rwa [E19ReferenceEdgeTransport.img_symm_img'] at hback
  · intro h
    exact denseBiglineInput_img e h

/-- Permutation invariance of exact semantic completability. -/
theorem completableDense_img_iff (e : Fin 13 ≃ Fin 13) (F : Fam) :
    E19SIScanStepInterface.CompletableDense (img e F) ↔
      E19SIScanStepInterface.CompletableDense F := by
  constructor
  · intro h
    rcases h with ⟨C, hsub, hd⟩
    refine ⟨img e.symm C, ?_, ?_⟩
    · have hsub' : img e.symm (img e F) ⊆ img e.symm C :=
        Finset.image_subset_image hsub
      rw [E19ReferenceEdgeTransport.img_symm_img'] at hsub'
      exact hsub'
    · exact denseBiglineInput_img e.symm hd
  · intro h
    rcases h with ⟨C, hsub, hd⟩
    exact ⟨img e C, Finset.image_subset_image hsub, denseBiglineInput_img e hd⟩

#print axioms validFam_subset
#print axioms validFam_of_completableDense
#print axioms completableDense_erase
#print axioms denseBiglineInput_img_iff
#print axioms completableDense_img_iff

end E19SICompletableDense
