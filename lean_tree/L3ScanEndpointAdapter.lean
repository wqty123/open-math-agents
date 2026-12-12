import BiglineFamilyBasic
import L3EndpointAdapters
import OrbitClosureAdapter
import PermutationNoOmission

/-!
Generic scan-closure adapter for the frozen L3 endpoint.

The computational scan certificate only has to certify representative-level insertions.
This file lifts that property to the literal endpoint statement over the finite
mathematical orbit closure of the representative catalog.
-/

namespace L3ScanEndpointAdapter

open BiglineFamilyBasic SizeInterMaximality
open L3EndpointAdapters OrbitClosureAdapter PermutationAction PermutationNoOmission

abbrev Fam13 := Finset (Finset (Fin 13))

theorem chooseCost_eq_lineCost (a : Finset (Fin 13)) :
    a.card.choose 2 - 1 = lineCost a := by
  unfold lineCost
  rw [Nat.choose_two_right]

theorem chooseCost_sum_eq_familyCost (F : Fam13) :
    (∑ a ∈ F, (a.card.choose 2 - 1)) = familyCost F := by
  unfold familyCost
  apply Finset.sum_congr rfl
  intro a ha
  exact chooseCost_eq_lineCost a

theorem validBigline_of_endpoint
    {F : Fam13}
    (hsize : ∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23) :
    ValidBigline F := by
  refine ⟨hsize, hlinear, ?_⟩
  rwa [chooseCost_sum_eq_familyCost] at hcost

theorem nonempty_of_size_lower {a : Finset (Fin 13)} (h : 3 ≤ a.card) : a.Nonempty := by
  rw [← Finset.card_pos]
  omega

/-- Lift representative-level scan closure to every family in the finite orbit closure.
The conclusion has exactly the endpoint shape: literal membership in `orbitClosure C0`
plus an explicit permutation image witness. -/
theorem endpoint_scanClosure_of_representative
    (C0 : Finset Fam13)
    (scanStep : ∀ R x, R ∈ C0 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ C0) (insert x R))
    {F : Fam13} {x : Finset (Fin 13)}
    (hF : F ∈ orbitClosure C0)
    (hxnot : x ∉ F)
    (hsize : ∀ a ∈ insert x F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ insert x F, (a.card.choose 2 - 1)) ≤ 23)
    (hdom : ∀ m ∈ insert x F, m.card ≤ x.card)
    (htied : ∀ m ∈ insert x F, m.card = x.card →
      ((insert x F).filter fun b => (b ∩ m).Nonempty).card ≤
        ((insert x F).filter fun b => (b ∩ x).Nonempty).card) :
    ∃ F' ∈ orbitClosure C0, ∃ e : Fin 13 ≃ Fin 13,
      insert x F = F'.image (Finset.map e.toEmbedding) := by
  classical
  have hvalid : ValidBigline (insert x F) :=
    validBigline_of_endpoint hsize hlinear hcost
  have hmemx : x ∈ insert x F := Finset.mem_insert_self x F
  have hnonempty : ∀ a ∈ insert x F, a.Nonempty := by
    intro a ha
    exact nonempty_of_size_lower (hsize a ha).1
  have hmaxpair := (maximalSI_iff_filterIntersects hmemx hnonempty).mp ⟨hdom, htied⟩
  have hmax : MaximalSI (insert x F) x := ⟨hmemx, hmaxpair.1, hmaxpair.2⟩
  have hparentOrbit : CertOrbit (fun Q => Q ∈ C0) F := by
    rw [mem_orbitClosure] at hF
    rcases hF with ⟨π, R, hR, himg⟩
    refine ⟨R, hR, π, ?_⟩
    rw [permFamily_eq_img]
    exact himg
  have hstepAll := certOrbit_stepClosed (fun Q => Q ∈ C0) ValidBigline
    (by
      intro π H
      exact (validBigline_permFamily_iff π H).symm)
    scanStep
  have hchildOrbit := hstepAll F x hparentOrbit hxnot hvalid hmax
  have hchildmem := mem_orbitClosure_of_certOrbit hchildOrbit
  rw [mem_orbitClosure] at hchildmem
  rcases hchildmem with ⟨e, R, hR, himg⟩
  refine ⟨R, mem_orbitClosure_of_mem_base hR, e, ?_⟩
  exact himg.symm

#print axioms chooseCost_eq_lineCost
#print axioms validBigline_of_endpoint
#print axioms endpoint_scanClosure_of_representative


/-- Endpoint-shaped scan closure from a labeled, bucket-conditional scan certificate.
This is weaker and production-faithful: evidence is required only for the literal parent
`F` when that parent lies in the leaf bucket.  It deliberately does not claim that such
evidence can be sharded by a non-orbit-invariant representative key. -/
theorem endpoint_scanClosure_of_labeled
    (C0 : Finset Fam13)
    (bucket : Fam13 → Prop)
    (scanStep : ∀ F x, CertOrbit (fun Q => Q ∈ C0) F → x ∉ F →
      ValidBigline (insert x F) → MaximalSI (insert x F) x → bucket F →
      CertOrbit (fun Q => Q ∈ C0) (insert x F))
    {F : Fam13} {x : Finset (Fin 13)}
    (hF : F ∈ orbitClosure C0)
    (hxnot : x ∉ F)
    (hsize : ∀ a ∈ insert x F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ insert x F, (a.card.choose 2 - 1)) ≤ 23)
    (hdom : ∀ m ∈ insert x F, m.card ≤ x.card)
    (htied : ∀ m ∈ insert x F, m.card = x.card →
      ((insert x F).filter fun b => (b ∩ m).Nonempty).card ≤
        ((insert x F).filter fun b => (b ∩ x).Nonempty).card)
    (hbucket : bucket F) :
    ∃ F' ∈ orbitClosure C0, ∃ e : Fin 13 ≃ Fin 13,
      insert x F = F'.image (Finset.map e.toEmbedding) := by
  have hvalid : ValidBigline (insert x F) :=
    validBigline_of_endpoint hsize hlinear hcost
  have hmemx : x ∈ insert x F := Finset.mem_insert_self x F
  have hnonempty : ∀ a ∈ insert x F, a.Nonempty := by
    intro a ha
    exact nonempty_of_size_lower (hsize a ha).1
  have hmaxpair := (maximalSI_iff_filterIntersects hmemx hnonempty).mp ⟨hdom, htied⟩
  have hmax : MaximalSI (insert x F) x := ⟨hmemx, hmaxpair.1, hmaxpair.2⟩
  have hparentOrbit : CertOrbit (fun Q => Q ∈ C0) F := by
    rw [mem_orbitClosure] at hF
    rcases hF with ⟨π, R, hR, himg⟩
    refine ⟨R, hR, π, ?_⟩
    rw [permFamily_eq_img]
    exact himg
  have hchildOrbit := scanStep F x hparentOrbit hxnot hvalid hmax hbucket
  have hchildmem := mem_orbitClosure_of_certOrbit hchildOrbit
  rw [mem_orbitClosure] at hchildmem
  rcases hchildmem with ⟨e, R, hR, himg⟩
  refine ⟨R, mem_orbitClosure_of_mem_base hR, e, ?_⟩
  exact himg.symm

/-- Direct literal coverage adapter.  Unlike scan-induction coverage, this is the form
needed when certificates are sharded by a bucket predicate: scan evidence for paths
outside the bucket is not required. -/
theorem endpoint_coverage_of_certCoverage
    (C0 : Finset Fam13)
    (bucket : Fam13 → Prop)
    (coverage : ∀ F : Fam13, ValidBigline F → bucket F →
      CertOrbit (fun Q => Q ∈ C0) F)
    {F : Fam13}
    (hsize : ∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23)
    (hbucket : bucket F) :
    F ∈ orbitClosure C0 := by
  exact mem_orbitClosure_of_certOrbit
    (coverage F (validBigline_of_endpoint hsize hlinear hcost) hbucket)

#print axioms endpoint_scanClosure_of_labeled
#print axioms endpoint_coverage_of_certCoverage


/-- Split constructor for representative scan steps.

The SS01 stream proves internal edges directly only while the child cost is at most 21.
High-cost children (22 or 23) must therefore come from an independent terminal/dense
coverage theorem.  This adapter makes that required architecture explicit. -/
theorem scanStep_of_internal_and_terminalCoverage
    {C0 : Finset Fam13}
    (internalStep : ∀ R x, R ∈ C0 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      familyCost (insert x R) ≤ 21 →
      CertOrbit (fun Q => Q ∈ C0) (insert x R))
    (terminalCoverage : ∀ H : Fam13, ValidBigline H → 22 ≤ familyCost H →
      CertOrbit (fun Q => Q ∈ C0) H) :
    ∀ R x, R ∈ C0 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ C0) (insert x R) := by
  intro R x hR hxnot hvalid hmax
  have hcostle : familyCost (insert x R) ≤ 23 := hvalid.2.2
  by_cases hlow : familyCost (insert x R) ≤ 21
  · exact internalStep R x hR hxnot hvalid hmax hlow
  · have hhigh : 22 ≤ familyCost (insert x R) := by omega
    exact terminalCoverage (insert x R) hvalid hhigh

#print axioms scanStep_of_internal_and_terminalCoverage


/-- Representative scan closure plus root membership proves the endpoint's strong literal
coverage over the orbit-closed catalog.  Bucket predicates can only make the endpoint
coverage antecedent stronger, so they need not appear in this generic adapter. -/
theorem endpoint_coverage_of_representative
    (C0 : Finset Fam13)
    (hroot : (∅ : Fam13) ∈ C0)
    (scanStep : ∀ R x, R ∈ C0 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ C0) (insert x R))
    {F : Fam13}
    (hsize : ∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23) :
    F ∈ orbitClosure C0 := by
  have hvalid : ValidBigline F := validBigline_of_endpoint hsize hlinear hcost
  have hall := all_valid_certOrbit_of_scanStep (fun Q => Q ∈ C0) ValidBigline
    hroot
    (by
      intro π H
      exact (validBigline_permFamily_iff π H).symm)
    (by
      intro H x hx hv
      exact validBigline_erase H x hv)
    scanStep
  exact mem_orbitClosure_of_certOrbit (hall F hvalid)

theorem root_mem_orbitClosure {C0 : Finset Fam13}
    (hroot : (∅ : Fam13) ∈ C0) : (∅ : Fam13) ∈ orbitClosure C0 :=
  mem_orbitClosure_of_mem_base hroot

#print axioms endpoint_coverage_of_representative
#print axioms root_mem_orbitClosure



/-- Validity of base representatives lifts to every literal member of the orbit closure.
This is exactly the extra member-validity conjunct in endpoint v1.1. -/
theorem endpoint_member_validity_orbitClosure
    {C0 : Finset Fam13}
    (hvalid0 : ∀ R ∈ C0, ValidBigline R)
    {F : Fam13} (hF : F ∈ orbitClosure C0) :
    (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 := by
  rw [mem_orbitClosure] at hF
  rcases hF with ⟨π, R, hR, himg⟩
  have hvalidR := hvalid0 R hR
  have hvalidPerm : ValidBigline (permFamily π R) :=
    (validBigline_permFamily_iff π R).mpr hvalidR
  rw [permFamily_eq_img] at hvalidPerm
  rw [himg] at hvalidPerm
  rcases hvalidPerm with ⟨hsize, hlinear, hcost⟩
  refine ⟨hsize, hlinear, ?_⟩
  rwa [chooseCost_sum_eq_familyCost]

#print axioms endpoint_member_validity_orbitClosure

end L3ScanEndpointAdapter
