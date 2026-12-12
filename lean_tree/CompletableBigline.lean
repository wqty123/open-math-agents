import BiglineFamilyBasic
import PermutationNoOmission

namespace CompletableBigline

variable {V : Type} [DecidableEq V]
open BiglineFamilyBasic PermutationAction PermutationNoOmission SizeInterMaximality

def support (F : Finset (Finset V)) : Finset V :=
  F.biUnion id

theorem mem_support (F : Finset (Finset V)) (v : V) :
    v ∈ support F ↔ ∃ L ∈ F, v ∈ L := by
  simp [support]

theorem support_permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) :
    support (permFamily π F) = (support F).image π := by
  ext v
  constructor
  · intro hv
    rw [mem_support] at hv
    rcases hv with ⟨A, hA, hvA⟩
    rw [mem_permFamily] at hA
    rcases hA with ⟨L, hL, rfl⟩
    rw [permLine, Finset.mem_image] at hvA
    rcases hvA with ⟨u, huL, rfl⟩
    exact Finset.mem_image_of_mem π ((mem_support F u).mpr ⟨L, hL, huL⟩)
  · intro hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨u, hu, rfl⟩
    rw [mem_support] at hu
    rcases hu with ⟨L, hL, huL⟩
    rw [mem_support]
    exact ⟨permLine π L, Finset.mem_image_of_mem (permLine π) hL,
      Finset.mem_image_of_mem π huL⟩

theorem support_card_permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) :
    (support (permFamily π F)).card = (support F).card := by
  rw [support_permFamily]
  exact Finset.card_image_of_injective (support F) π.injective

/-- A dense feasible completion: a valid big-line family whose support is at least 12. -/
def DenseTarget (C : Finset (Finset V)) : Prop :=
  ValidBigline C ∧ 12 ≤ (support C).card

/-- Scan validity in the strong semantic sense: the prefix can still be completed to a
dense feasible target.  This is hereditary under deletion by construction, so it is the
correct validity predicate for deletion no-omission even when the concrete scan uses only
sound arithmetic approximations of completability. -/
def Completable (F : Finset (Finset V)) : Prop :=
  ∃ C, F ⊆ C ∧ DenseTarget C

theorem denseTarget_permFamily_of_dense (π : Equiv.Perm V) (C : Finset (Finset V))
    (h : DenseTarget C) : DenseTarget (permFamily π C) := by
  rcases h with ⟨hv, hs⟩
  constructor
  · exact (validBigline_permFamily_iff π C).mpr hv
  · rw [support_card_permFamily]
    exact hs

theorem denseTarget_permFamily_iff (π : Equiv.Perm V) (C : Finset (Finset V)) :
    DenseTarget (permFamily π C) ↔ DenseTarget C := by
  constructor
  · intro h
    have hback := denseTarget_permFamily_of_dense π.symm (permFamily π C) h
    rwa [permFamily_symm_right] at hback
  · intro h
    exact denseTarget_permFamily_of_dense π C h

theorem permFamily_subset (π : Equiv.Perm V) {F C : Finset (Finset V)}
    (h : F ⊆ C) : permFamily π F ⊆ permFamily π C := by
  intro A hA
  rw [mem_permFamily] at hA
  rcases hA with ⟨L, hL, rfl⟩
  exact Finset.mem_image_of_mem (permLine π) (h hL)

theorem completable_permFamily_of_completable (π : Equiv.Perm V) {F : Finset (Finset V)}
    (h : Completable F) : Completable (permFamily π F) := by
  rcases h with ⟨C, hsub, hd⟩
  exact ⟨permFamily π C, permFamily_subset π hsub, denseTarget_permFamily_of_dense π C hd⟩

theorem completable_permFamily_iff (π : Equiv.Perm V) (F : Finset (Finset V)) :
    Completable (permFamily π F) ↔ Completable F := by
  constructor
  · intro h
    have hback := completable_permFamily_of_completable π.symm h
    rwa [permFamily_symm_right] at hback
  · intro h
    exact completable_permFamily_of_completable π h

theorem completable_erase (H : Finset (Finset V)) (x : Finset V) :
    Completable H → Completable (H.erase x) := by
  intro h
  rcases h with ⟨C, hsub, hd⟩
  refine ⟨C, ?_, hd⟩
  intro L hL
  exact hsub (Finset.mem_of_mem_erase hL)

/-- Dense deletion completeness for completable families, modulo only the scan-step
certificate.  This is sharper than the base-validity corollary: the scan only has to cover
insertions that can still reach a dense feasible completion, exactly the states occurring
on deletion chains of actual Erdős-19 dense targets. -/
theorem all_completable_certOrbit_of_scanStep
    (Certified : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (scanStep : ∀ R x, Certified R → x ∉ R →
      Completable (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R)) :
    ∀ H, Completable H → CertOrbit Certified H := by
  apply all_valid_certOrbit_of_scanStep Certified Completable hroot
  · intro π H
    exact (completable_permFamily_iff π H).symm
  · intro H x hx hv
    exact completable_erase H x hv
  · exact scanStep

#print axioms all_completable_certOrbit_of_scanStep

theorem completable_of_denseTarget (H : Finset (Finset V)) (h : DenseTarget H) :
    Completable H :=
  ⟨H, Finset.Subset.rfl, h⟩

/-- Direct coverage statement for dense targets. -/
theorem all_denseTarget_certOrbit_of_scanStep
    (Certified : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (scanStep : ∀ R x, Certified R → x ∉ R →
      Completable (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R)) :
    ∀ H, DenseTarget H → CertOrbit Certified H := by
  intro H hH
  exact all_completable_certOrbit_of_scanStep Certified hroot scanStep H
    (completable_of_denseTarget H hH)

#print axioms all_denseTarget_certOrbit_of_scanStep

#print axioms completable_permFamily_iff
#print axioms completable_erase

end CompletableBigline
