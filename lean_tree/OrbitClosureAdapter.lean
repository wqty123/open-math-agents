import PermutationNoOmission
import E19m.Sat
import Mathlib.Data.Fintype.Perm

/-!
Abstract orbit closure used by the frozen L3 endpoint.

This closure is a mathematical finite set.  It is not part of any `by decide`
computation path.
-/

namespace OrbitClosureAdapter

open PermutationAction PermutationNoOmission E19Sat

abbrev Fam13 := Finset (Finset (Fin 13))

theorem permLine_eq_map (π : Fin 13 ≃ Fin 13) (L : Finset (Fin 13)) :
    permLine π L = L.map π.toEmbedding := by
  unfold permLine
  rw [Finset.map_eq_image π.toEmbedding]
  rfl

theorem permFamily_eq_img (π : Fin 13 ≃ Fin 13) (F : Fam13) :
    permFamily π F = img π F := by
  unfold permFamily img
  congr 1
  funext L
  exact permLine_eq_map π L

/-- Finite mathematical saturation of a representative catalog under all vertex permutations. -/
def orbitClosure (C0 : Finset Fam13) : Finset Fam13 :=
  (Finset.univ : Finset (Fin 13 ≃ Fin 13)).biUnion fun π => C0.image (img π)

theorem mem_orbitClosure {C0 : Finset Fam13} {F : Fam13} :
    F ∈ orbitClosure C0 ↔ ∃ π : Fin 13 ≃ Fin 13, ∃ R ∈ C0, img π R = F := by
  unfold orbitClosure
  simp

theorem base_subset_orbitClosure (C0 : Finset Fam13) :
    C0 ⊆ orbitClosure C0 := by
  intro F hF
  rw [mem_orbitClosure]
  refine ⟨1, F, hF, ?_⟩
  rw [← permFamily_eq_img]
  exact permFamily_one F

theorem mem_orbitClosure_of_mem_base {C0 : Finset Fam13} {F : Fam13}
    (h : F ∈ C0) : F ∈ orbitClosure C0 :=
  base_subset_orbitClosure C0 h

theorem mem_orbitClosure_of_certOrbit {C0 : Finset Fam13} {F : Fam13}
    (h : CertOrbit (fun R => R ∈ C0) F) : F ∈ orbitClosure C0 := by
  rcases h with ⟨R, hR, π, hπ⟩
  rw [mem_orbitClosure]
  refine ⟨π, R, hR, ?_⟩
  rw [← permFamily_eq_img]
  exact hπ

#print axioms permFamily_eq_img
#print axioms mem_orbitClosure
#print axioms base_subset_orbitClosure
#print axioms mem_orbitClosure_of_certOrbit

end OrbitClosureAdapter
