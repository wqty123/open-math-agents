import SizeInterScanSemantics
import PermutationNoOmission
import BiglineNoOmission

namespace SizeInterCoverageInterface

variable {V : Type} [DecidableEq V]
open BiglineFamilyBasic SizeInterMaximality PermutationNoOmission SizeInterScanSemantics BiglineNoOmission

/-- Coverage of the executable scan predicate implies the abstract scan-step obligation.
`hcertvalid` is the invariant that every certified representative is itself a valid
big-line family. -/
theorem scanStep_of_scanInsertionCoverage
    (Certified : Finset (Finset V) → Prop)
    (hcertvalid : ∀ R, Certified R → ValidBigline R)
    (hcover : ∀ R x, Certified R → ScanInsertionOK R x →
      CertOrbit Certified (insert x R)) :
    ∀ R x, Certified R → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R) := by
  intro R x hcert hxnot hv hmax
  apply hcover R x hcert
  exact scanInsertionOK_of_valid_and_maximal (hcertvalid R hcert) hxnot hv hmax

/-- Final base-validity coverage theorem in certificate-facing form.  The finite kernel
artifact only has to establish `hcover` for scan-relevant insertions; all deletion
induction, permutation transport, and representative no-omission are already finished. -/
theorem all_validBigline_certOrbit_of_scanInsertionCoverage
    (Certified : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (hcertvalid : ∀ R, Certified R → ValidBigline R)
    (hcover : ∀ R x, Certified R → ScanInsertionOK R x →
      CertOrbit Certified (insert x R)) :
    ∀ H, ValidBigline H → CertOrbit Certified H := by
  exact all_validBigline_certOrbit_of_scanStep Certified hroot
    (scanStep_of_scanInsertionCoverage Certified hcertvalid hcover)

#print axioms scanStep_of_scanInsertionCoverage
#print axioms all_validBigline_certOrbit_of_scanInsertionCoverage

end SizeInterCoverageInterface
