import BiglineCompletionInterface
import E19m.SizeInterMaximality
import E19m.ReferenceEdgeTransport

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality

namespace E19SIScanStepInterface

abbrev Fam := Finset (Finset (Fin 13))

/-- Exact semantic completability for the finite dense-H4 leaf.

Unlike a base arithmetic validity predicate, this says that the partial family is an
actual subfamily of some dense target.  `SAT2023EFLInterface.DenseBiglineInput`
contains the full target constraints, including line count `6..11`, support at least
12, linearity, sizes `3..5`, and cost at most 23. -/
def CompletableDense (F : Fam) : Prop :=
  ∃ C : Fam, F ⊆ C ∧ SAT2023EFLInterface.DenseBiglineInput C

/-- Stream-oriented certified-orbit witness.  This is exactly the orientation verified
for SICM type-1/type-2 reference edges: the certified child representative is the
forward permutation image of the labeled insertion. -/
def CertOrbitStream (Certified : Fam → Prop) (H : Fam) : Prop :=
  ∃ Q : Fam, Certified Q ∧ ∃ π : Fin 13 ≃ Fin 13, Q = img π H

/-- The exact remaining scan-step obligation for DVFEC/SICM.

For every certified representative `R` and every insertion `x` which is both
size/intersection maximal and still completable to a dense target, the transition
stream must contain a definition or reference edge whose child representative matches
`insert x R` up to the explicit forward permutation recorded in the stream. -/
def ScanStepCertificate (Certified : Fam → Prop) : Prop :=
  ∀ R x, Certified R → x ∉ R →
    CompletableDense (insert x R) → MaximalSI (insert x R) x →
    CertOrbitStream Certified (insert x R)

/-- Inverse-orbit form used by the representative no-omission theorem.  The two forms
are equivalent by taking the inverse permutation; no repacking of stream witnesses is
needed. -/
def CertOrbitInverse (Certified : Fam → Prop) (H : Fam) : Prop :=
  ∃ Q : Fam, Certified Q ∧ ∃ π : Fin 13 ≃ Fin 13, img π Q = H

theorem certOrbitInverse_of_stream {Certified : Fam → Prop} {H : Fam}
    (h : CertOrbitStream Certified H) : CertOrbitInverse Certified H := by
  rcases h with ⟨Q, hcert, π, hπ⟩
  refine ⟨Q, hcert, π.symm, ?_⟩
  rw [hπ]
  exact E19ReferenceEdgeTransport.img_symm_img' π H

theorem certOrbitStream_of_inverse {Certified : Fam → Prop} {H : Fam}
    (h : CertOrbitInverse Certified H) : CertOrbitStream Certified H := by
  rcases h with ⟨Q, hcert, π, hπ⟩
  refine ⟨Q, hcert, π.symm, ?_⟩
  rw [← hπ]
  exact (E19ReferenceEdgeTransport.img_symm_img' π Q).symm

#print axioms certOrbitInverse_of_stream
#print axioms certOrbitStream_of_inverse

end E19SIScanStepInterface
