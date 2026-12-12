import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import SizeInterMaximality
import SizeInterNoOmission
import PermutationAction

namespace PermutationNoOmission

variable {V : Type} [DecidableEq V]
open SizeInterMaximality PermutationAction

def SameOrbit (F G : Finset (Finset V)) : Prop :=
  ∃ π : Equiv.Perm V, permFamily π F = G

def CertOrbit (Certified : Finset (Finset V) → Prop) (H : Finset (Finset V)) : Prop :=
  ∃ R, Certified R ∧ SameOrbit R H

theorem sameOrbit_refl (F : Finset (Finset V)) : SameOrbit F F := by
  refine ⟨1, ?_⟩
  exact permFamily_one F

theorem sameOrbit_symm {F G : Finset (Finset V)} :
    SameOrbit F G → SameOrbit G F := by
  intro h
  rcases h with ⟨π, hπ⟩
  refine ⟨π.symm, ?_⟩
  rw [← hπ]
  exact permFamily_symm_right π F

theorem sameOrbit_trans {F G H : Finset (Finset V)} :
    SameOrbit F G → SameOrbit G H → SameOrbit F H := by
  intro h1 h2
  rcases h1 with ⟨π, hπ⟩
  rcases h2 with ⟨σ, hσ⟩
  refine ⟨σ * π, ?_⟩
  rw [permFamily_comp, hπ, hσ]

theorem certOrbit_self (Certified : Finset (Finset V) → Prop) {H : Finset (Finset V)}
    (h : Certified H) : CertOrbit Certified H := by
  exact ⟨H, h, sameOrbit_refl H⟩

/-- A validated reference edge yields orbit certification.  In DVFECSI01 the edge witness
maps the labeled child forward onto an already certified representative; the inverse of
that explicit permutation is exactly the orbit direction used by no-omission. -/
theorem certOrbit_of_referenceEdge
    (Certified : Finset (Finset V) → Prop)
    {child representative : Finset (Finset V)} (π : Equiv.Perm V)
    (hrep : Certified representative)
    (hmap : permFamily π child = representative) :
    CertOrbit Certified child := by
  refine ⟨representative, hrep, π.symm, ?_⟩
  rw [← hmap]
  exact permFamily_symm_right π child

#print axioms certOrbit_of_referenceEdge

#print axioms sameOrbit_symm
#print axioms sameOrbit_trans

/-- Representative-level scan closure implies labeled closure up to permutation orbits.

This isolates exactly what the canonicalized enumeration certificate must provide:
for every certified representative, every valid maximal insertion is certified *up to
orbit*.  No canonicalization correctness is assumed; all comparisons are transported by
explicit vertex permutations. -/
theorem certOrbit_stepClosed
    (Certified Valid : Finset (Finset V) → Prop)
    (hvalidperm : ∀ π H, Valid H ↔ Valid (permFamily π H))
    (scanStep : ∀ R x, Certified R → x ∉ R →
      Valid (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R)) :
    ∀ F x, CertOrbit Certified F → x ∉ F →
      Valid (insert x F) → MaximalSI (insert x F) x →
      CertOrbit Certified (insert x F) := by
  intro F x hcF hxnot hv hxmax
  rcases hcF with ⟨R, hcertR, π, hperm⟩
  let x0 := permLine π.symm x
  have hxx : permLine π x0 = x := by
    exact permLine_symm_left π x
  have hx0not : x0 ∉ R := by
    intro hx0
    have hmem : permLine π x0 ∈ permFamily π R := Finset.mem_image_of_mem (permLine π) hx0
    rw [hxx, hperm] at hmem
    exact hxnot hmem
  have hinsertperm : permFamily π (insert x0 R) = insert x F := by
    rw [permFamily_insert, hxx, hperm]
  have hv0 : Valid (insert x0 R) := by
    have hp := hvalidperm π (insert x0 R)
    apply hp.mpr
    rwa [hinsertperm]
  have hmax0 : MaximalSI (insert x0 R) x0 := by
    have hp := maximalSI_permLine π (insert x0 R) x0
    apply hp.mpr
    rwa [hinsertperm, hxx]
  have hc0 := scanStep R x0 hcertR hx0not hv0 hmax0
  rcases hc0 with ⟨Q, hcertQ, σ, hσ⟩
  refine ⟨Q, hcertQ, π * σ, ?_⟩
  rw [permFamily_comp, hσ, hinsertperm]

#print axioms certOrbit_stepClosed

/-- Full representative no-omission theorem.

If the scan certifies every valid maximal insertion up to an explicit orbit, then every
valid labeled family is represented by a certified state up to an explicit vertex
permutation.  This is the orbit-level form of deletion completeness needed by DVFECSI01. -/
theorem all_valid_certOrbit_of_scanStep
    (Certified Valid : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (hvalidperm : ∀ π H, Valid H ↔ Valid (permFamily π H))
    (hereditary : ∀ H x, x ∈ H → Valid H → Valid (H.erase x))
    (scanStep : ∀ R x, Certified R → x ∉ R →
      Valid (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R)) :
    ∀ H, Valid H → CertOrbit Certified H := by
  have hrootOrbit : CertOrbit Certified ∅ := by
    refine ⟨∅, hroot, 1, ?_⟩
    exact permFamily_one ∅
  have hstep : ∀ F x, CertOrbit Certified F → x ∉ F →
      Valid (insert x F) → MaximalSI (insert x F) x →
      CertOrbit Certified (insert x F) :=
    certOrbit_stepClosed Certified Valid hvalidperm scanStep
  exact SizeInterNoOmission.all_valid_certified_of_stepClosed
    (CertOrbit Certified) Valid hrootOrbit hereditary hstep

#print axioms all_valid_certOrbit_of_scanStep

end PermutationNoOmission
