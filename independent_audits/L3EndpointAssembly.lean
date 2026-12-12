import L3ScanEndpointAdapter
import L3ColoringOrbitAdapter

/-!
Full assembly of frozen leaf endpoint v1.1 from representative-catalog obligations.
-/

namespace L3EndpointAssembly

open BiglineFamilyBasic SizeInterMaximality
open L3EndpointAdapters L3ScanEndpointAdapter L3ColoringOrbitAdapter
open PermutationNoOmission OrbitClosureAdapter

abbrev Fam13 := Finset (Finset (Fin 13))

/-- Parent-bucket code in the exact endpoint template. -/
def bucketCode (F : Fam13) : Nat :=
  ∑ a ∈ F, ∑ v ∈ a, 2 ^ v.val

/-- Exact frozen endpoint shape v1.1, parameterized by bucket bounds. -/
def LeafEndpoint (LO HI : Nat) : Prop :=
  ∃ C : Finset (Finset (Finset (Fin 13))),
    (∅ : Finset (Finset (Fin 13))) ∈ C ∧
    (∀ F ∈ C, (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23) ∧
    (∀ F ∈ C, ∀ x : Finset (Fin 13), x ∉ F →
      (∀ a ∈ insert x F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ insert x F, (a.card.choose 2 - 1)) ≤ 23 →
      (∀ m ∈ insert x F, m.card ≤ x.card) →
      (∀ m ∈ insert x F, m.card = x.card →
        ((insert x F).filter fun b => (b ∩ m).Nonempty).card ≤
        ((insert x F).filter fun b => (b ∩ x).Nonempty).card) →
      LO ≤ bucketCode F ∧ bucketCode F < HI →
      ∃ F' ∈ C, ∃ e : Fin 13 ≃ Fin 13,
        insert x F = F'.image (Finset.map e.toEmbedding)) ∧
    (∀ F ∈ C,
      (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 →
      6 ≤ F.card → F.card ≤ 11 → (F.biUnion id).card = 12 →
      ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
        A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
        B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
        A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
    (∀ F : Finset (Finset (Fin 13)),
      (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 →
      LO ≤ bucketCode F ∧ bucketCode F < HI →
      F ∈ C)

/-- Representative-level obligations suffice for the full frozen endpoint.

`scanStep` can be supplied either by the all-branch stream adapter or by the
internal-plus-terminal split.  `hcolor0` is the only coloring-specific input and is required only for dense representatives. -/
theorem leafEndpoint_of_representativeCatalog
    (LO HI : Nat)
    (C0 : Finset Fam13)
    (hroot : (∅ : Fam13) ∈ C0)
    (hvalid0 : ∀ R ∈ C0, ValidBigline R)
    (scanStep : ∀ R x, R ∈ C0 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ C0) (insert x R))
    (hcolor0 : ∀ R ∈ C0, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R) :
    LeafEndpoint LO HI := by
  refine ⟨orbitClosure C0, root_mem_orbitClosure hroot, ?_, ?_, ?_, ?_⟩
  · intro F hF
    exact endpoint_member_validity_orbitClosure hvalid0 hF
  · intro F hF x hxnot hsize hlinear hcost hdom htied hbucket
    exact endpoint_scanClosure_of_representative C0 scanStep hF hxnot
      hsize hlinear hcost hdom htied
  · intro F hF _hsize _hlinear _hcost hc6 hc11 hsupport
    rcases properColoring13_orbitClosure_of_dense hcolor0 hF hc6 hc11 hsupport with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro A B hA hB hne hmeet
    apply hc A B
    · simpa [colorObjects, implicitPairs] using hA
    · simpa [colorObjects, implicitPairs] using hB
    · exact hne
    · exact hmeet
  · intro F hsize hlinear hcost hbucket
    exact endpoint_coverage_of_representative C0 hroot scanStep hsize hlinear hcost

#print axioms LeafEndpoint
#print axioms leafEndpoint_of_representativeCatalog


/-- Production-faithful endpoint assembly.

Unlike `leafEndpoint_of_representativeCatalog`, scan and coverage evidence are required
only for literal families inside the leaf bucket.  This matches the frozen endpoint
quantifiers and avoids certifying scan transitions from out-of-bucket parents such as
the root.  It also makes explicit that supplying such evidence from representative-only
compression is a nontrivial production obligation when the bucket key is not orbit
invariant. -/
theorem leafEndpoint_of_bucketWitnesses
    (LO HI : Nat)
    (C0 : Finset Fam13)
    (hroot : (∅ : Fam13) ∈ C0)
    (hvalid0 : ∀ R ∈ C0, ValidBigline R)
    (scanStep : ∀ F x, CertOrbit (fun Q => Q ∈ C0) F → x ∉ F →
      ValidBigline (insert x F) → MaximalSI (insert x F) x →
      LO ≤ bucketCode F → bucketCode F < HI →
      CertOrbit (fun Q => Q ∈ C0) (insert x F))
    (coverage : ∀ F : Fam13, ValidBigline F →
      LO ≤ bucketCode F → bucketCode F < HI →
      CertOrbit (fun Q => Q ∈ C0) F)
    (hcolor0 : ∀ R ∈ C0, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R) :
    LeafEndpoint LO HI := by
  refine ⟨orbitClosure C0, ?_, ?_, ?_, ?_, ?_⟩
  · exact root_mem_orbitClosure hroot
  · intro F hF
    exact endpoint_member_validity_orbitClosure hvalid0 hF
  · intro F hFC x hxnot hsize hlinear hcost hdom htied hbucket
    exact endpoint_scanClosure_of_labeled C0 (fun G => LO ≤ bucketCode G ∧ bucketCode G < HI)
      (fun G y hy hyn hv hm hb => scanStep G y hy hyn hv hm hb.1 hb.2)
      hFC hxnot hsize hlinear hcost hdom htied hbucket
  · intro F hF _hsize _hlinear _hcost hc6 hc11 hsupport
    rcases properColoring13_orbitClosure_of_dense hcolor0 hF hc6 hc11 hsupport with ⟨c, hc⟩
    exact ⟨c, hc⟩
  · intro F hsize hlinear hcost hbucket
    exact endpoint_coverage_of_certCoverage C0
      (fun G => LO ≤ bucketCode G ∧ bucketCode G < HI)
      (fun G hv hb => coverage G hv hb.1 hb.2)
      hsize hlinear hcost hbucket

#print axioms leafEndpoint_of_bucketWitnesses

end L3EndpointAssembly
