import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CompletableBigline
import SizeInterScanSemantics

/-!
# Scan coverage specialized to completable dense big-line families

The production scan may safely ignore branches that cannot reach a dense feasible
target.  This file strengthens the certificate-facing no-omission interface from base
validity to completability.  Extra scan edges are harmless; the only completeness
obligation is for insertions that remain completable.
-/

namespace CompletableScanCoverage

variable {V : Type} [DecidableEq V]
open BiglineFamilyBasic SizeInterScanSemantics SizeInterMaximality PermutationNoOmission CompletableBigline

/-- A subfamily of a valid big-line family is valid. -/
theorem validBigline_of_subset {F C : Finset (Finset V)}
    (hsub : F ⊆ C) (hv : ValidBigline C) : ValidBigline F := by
  rcases hv with ⟨hsz, hlin, hcost⟩
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    exact hsz L (hsub hL)
  · intro a ha b hb hne
    exact hlin a (hsub ha) b (hsub hb) hne
  · exact (Finset.sum_le_sum_of_subset hsub).trans hcost

/-- In particular every completable family is itself base-valid. -/
theorem validBigline_of_completable {F : Finset (Finset V)}
    (h : Completable F) : ValidBigline F := by
  rcases h with ⟨C, hsub, hd⟩
  exact validBigline_of_subset hsub hd.1

/-- Completable scan-step obligations follow from scan-insertion coverage. -/
theorem scanStep_of_completableScanInsertionCoverage
    (Certified : Finset (Finset V) → Prop)
    (hcertvalid : ∀ R, Certified R → ValidBigline R)
    (hcover : ∀ R x, Certified R → ScanInsertionOK R x →
      Completable (insert x R) → CertOrbit Certified (insert x R)) :
    ∀ R x, Certified R → x ∉ R →
      Completable (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R) := by
  intro R x hcert hxnot hcomp hmax
  have hvalid := validBigline_of_completable hcomp
  exact hcover R x hcert
    (scanInsertionOK_of_valid_and_maximal (hcertvalid R hcert) hxnot hvalid hmax) hcomp

/-- Final completable coverage theorem in certificate-facing form.  This is sharper than
`all_validBigline_certOrbit_of_scanInsertionCoverage`: low-support terminal branches and
other dead-end scan branches may be pruned provided no completable insertion is omitted. -/
theorem all_completable_certOrbit_of_scanInsertionCoverage
    (Certified : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (hcertvalid : ∀ R, Certified R → ValidBigline R)
    (hcover : ∀ R x, Certified R → ScanInsertionOK R x →
      Completable (insert x R) → CertOrbit Certified (insert x R)) :
    ∀ H, Completable H → CertOrbit Certified H := by
  exact all_completable_certOrbit_of_scanStep Certified hroot
    (scanStep_of_completableScanInsertionCoverage Certified hcertvalid hcover)

/-- Direct dense-target consequence. -/
theorem all_denseTarget_certOrbit_of_scanInsertionCoverage
    (Certified : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (hcertvalid : ∀ R, Certified R → ValidBigline R)
    (hcover : ∀ R x, Certified R → ScanInsertionOK R x →
      Completable (insert x R) → CertOrbit Certified (insert x R)) :
    ∀ H, DenseTarget H → CertOrbit Certified H := by
  intro H hH
  exact all_completable_certOrbit_of_scanInsertionCoverage Certified hroot hcertvalid hcover H
    (completable_of_denseTarget H hH)

#print axioms validBigline_of_completable
#print axioms all_completable_certOrbit_of_scanInsertionCoverage
#print axioms all_denseTarget_certOrbit_of_scanInsertionCoverage

/-- A cost-22/23 family has no room for any further valid big line.  Hence it is
completable only when it is already a dense target.  This is the formal justification
for discarding low-support terminal insertion children without reference or coloring
certificates. -/
theorem not_completable_of_familyCost_ge22_of_support_lt
    {F : Finset (Finset V)}
    (hcostF : 22 ≤ familyCost F)
    (hsupport : (support F).card < 12) :
    ¬ Completable F := by
  classical
  intro hcomp
  rcases hcomp with ⟨C, hsub, hd⟩
  rcases hd with ⟨hvC, hsuppC⟩
  by_cases hCF : C ⊆ F
  · have heq : F = C := Finset.Subset.antisymm hsub hCF
    have hsame : (support F).card = (support C).card := by rw [heq]
    rw [hsame] at hsupport
    omega
  · have hex : ∃ x ∈ C, x ∉ F := by
      by_contra hn
      apply hCF
      intro x hxC
      by_contra hxF
      exact hn ⟨x, hxC, hxF⟩
    rcases hex with ⟨x, hxC, hxF⟩
    have hsuberase : F ⊆ C.erase x := by
      intro L hL
      have hLC : L ∈ C := hsub hL
      have hne : L ≠ x := by
        intro h
        subst h
        exact hxF hL
      exact Finset.mem_erase.mpr ⟨hne, hLC⟩
    have hxnoterase : x ∉ C.erase x := by simp
    have hinsert : insert x (C.erase x) = C := Finset.insert_erase hxC
    have hcostcalc : familyCost C = lineCost x + familyCost (C.erase x) := by
      calc
        familyCost C = familyCost (insert x (C.erase x)) :=
          congrArg familyCost hinsert.symm
        _ = lineCost x + familyCost (C.erase x) :=
          familyCost_insert (C.erase x) x hxnoterase
    have hxsize := hvC.1 x hxC
    have hx2 := BiglineFamilyBasic.lineCost_ge_two_of_size_range x hxsize.1 hxsize.2
    have hleFerase : familyCost F ≤ familyCost (C.erase x) :=
      Finset.sum_le_sum_of_subset hsuberase
    have hcostC : familyCost C ≤ 23 := hvC.2.2
    rw [hcostcalc] at hcostC
    omega

#print axioms not_completable_of_familyCost_ge22_of_support_lt

end CompletableScanCoverage
