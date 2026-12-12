import BiglineFamilyBasic
import PermutationNoOmission
import SizeInterMaximality

namespace BiglineNoOmission

variable {V : Type} [DecidableEq V]
open BiglineFamilyBasic PermutationAction PermutationNoOmission SizeInterMaximality

/-- Concrete dense-bigline deletion completeness, modulo only the scan-step certificate.

Once the scan proves that every legal maximal insertion into every certified representative
is covered up to explicit permutation, every cost-bounded linear big-line family is covered
up to explicit permutation. -/
theorem all_validBigline_certOrbit_of_scanStep
    (Certified : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (scanStep : ∀ R x, Certified R → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R)) :
    ∀ H, ValidBigline H → CertOrbit Certified H := by
  apply all_valid_certOrbit_of_scanStep Certified ValidBigline hroot
  · intro π H
    exact (validBigline_permFamily_iff π H).symm
  · intro H x hx hv
    exact validBigline_erase H x hv
  · exact scanStep

#print axioms all_validBigline_certOrbit_of_scanStep

end BiglineNoOmission
