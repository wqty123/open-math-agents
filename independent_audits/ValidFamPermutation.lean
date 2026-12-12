import E19m.MaxDeletionWeighted
import E19m.ReferenceEdgeTransport

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19ValidFamPermutation

abbrev Fam := Finset (Finset (Fin 13))

theorem validFam_img (e : Fin 13 ≃ Fin 13) {W : Fam}
    (hW : E19WeightedDegreeDeletion.ValidFam W) :
    E19WeightedDegreeDeletion.ValidFam (img e W) := by
  obtain ⟨hsize,hlin,hcost⟩ := hW
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨u0,hu0,rfl⟩ := Finset.mem_image.mp hu
    rw [Finset.card_map]
    exact hsize u0 hu0
  · intro u hu v hv hne
    obtain ⟨u0,hu0,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v0,hv0,rfl⟩ := Finset.mem_image.mp hv
    have hne0 : u0 ≠ v0 := by
      intro hEq
      apply hne
      rw [hEq]
    rw [← Finset.map_inter, Finset.card_map]
    exact hlin u0 hu0 v0 hv0 hne0
  · have hcostimg : costF (img e W) = costF W := costF_img e W
    rw [hcostimg]
    exact hcost

theorem validFam_img_iff (e : Fin 13 ≃ Fin 13) (W : Fam) :
    E19WeightedDegreeDeletion.ValidFam (img e W) ↔
      E19WeightedDegreeDeletion.ValidFam W := by
  constructor
  · intro h
    have hback := validFam_img e.symm h
    rwa [E19ReferenceEdgeTransport.img_symm_img'] at hback
  · intro h
    exact validFam_img e h

#print axioms validFam_img
#print axioms validFam_img_iff

end E19ValidFamPermutation
