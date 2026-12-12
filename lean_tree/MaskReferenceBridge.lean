import E19m.Bridge
import E19BiglineBridge
import PermutationNoOmission

namespace MaskReferenceBridge

open E19Atomic E19AtomicMask E19BiglineBridge PermutationAction PermutationNoOmission

def maskFamily (blocks : List Nat) : Finset (Finset (Fin 13)) :=
  blocks.toFinset.image (decode 13)

/-- Exact semantic meaning of a certificate reference edge: applying the explicit
bit-level vertex permutation to every child mask yields precisely the representative
family as a `permFamily` orbit image. -/
theorem permFamily_maskFamily_eq_of_applyMaskPos
    (hn : 0 < 13) {w : Nat} (hperm : permOK 13 w = true)
    (child representative : List Nat)
    (hmap : child.map (applyMaskPos 13 w) = representative) :
    permFamily (posEquiv hn hperm) (maskFamily child) = maskFamily representative := by
  rw [← hmap]
  unfold maskFamily
  rw [permFamily_eq_img]
  exact (image_relabel hn hperm child).symm

/-- Certificate-facing orbit constructor for a reference edge. -/
theorem certOrbit_of_maskReferenceEdge
    (Certified : Finset (Finset (Fin 13)) → Prop)
    (hn : 0 < 13) {w : Nat} (hperm : permOK 13 w = true)
    (child representative : List Nat)
    (hrep : Certified (maskFamily representative))
    (hmap : child.map (applyMaskPos 13 w) = representative) :
    CertOrbit Certified (maskFamily child) := by
  exact certOrbit_of_referenceEdge Certified (posEquiv hn hperm) hrep
    (permFamily_maskFamily_eq_of_applyMaskPos hn hperm child representative hmap)

#print axioms permFamily_maskFamily_eq_of_applyMaskPos
#print axioms certOrbit_of_maskReferenceEdge

end MaskReferenceBridge
