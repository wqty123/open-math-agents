import LabeledRoundRobinEndpoint
import CompatiblePairColoringEndpoint

/-!
# Labeled cyclic certificates are compatible pair-coloring certificates

The compatible-pair endpoint is a strict weakening of the labeled cyclic round-robin endpoint:
the vertex-label permutation induces a proper coloring of every pair of vertices, and cyclic
safety implies the purely combinatorial compatibility condition.
-/

namespace LabeledToCompatibleBridge

open Finset
open scoped Classical
open LabeledCyclicRoundRobinGlue
open LabeledRoundRobinEndpoint
open CompatiblePairColoringEndpoint
open Order8LowcliqueOMAAdapter
open LowcliqueCyclicRoundRobinGlue

/-- The proper coloring of all unordered vertex pairs induced by a labeled cyclic round-robin
factorization. -/
noncomputable def labeledCompletePairColor (π : Fin 13 ≃ Fin 13) :
    Finset (Fin 13) → Fin 13 :=
  fun e => e.sum fun x => π x

theorem labeledCompletePairColor_pair (π : Fin 13 ≃ Fin 13) {x y : Fin 13} (hxy : x ≠ y) :
    labeledCompletePairColor π ({x, y} : Finset (Fin 13)) = labelCycColor13 π x y := by
  rw [labeledCompletePairColor, Finset.sum_pair hxy]
  rfl

/-- The induced complete-pair coloring is proper at every vertex. -/
theorem labeledCompletePairColor_proper (π : Fin 13 ≃ Fin 13)
    {e f : Finset (Fin 13)} (he2 : e.card = 2) (hf2 : f.card = 2)
    (hef : e ≠ f) (hmeet : (e ∩ f).Nonempty) :
    labeledCompletePairColor π e ≠ labeledCompletePairColor π f := by
  classical
  obtain ⟨x, hx⟩ := hmeet
  have hxe : x ∈ e := (Finset.mem_inter.mp hx).1
  have hxf : x ∈ f := (Finset.mem_inter.mp hx).2
  obtain ⟨y, hye, hyx⟩ := Finset.exists_mem_ne (by rw [he2]; norm_num) x
  obtain ⟨z, hzf, hzx⟩ := Finset.exists_mem_ne (by rw [hf2]; norm_num) x
  have hepair := eq_pair_of_card_two_of_mem_of_mem he2 hyx.symm hxe hye
  have hfpair := eq_pair_of_card_two_of_mem_of_mem hf2 hzx.symm hxf hzf
  have hyz : y ≠ z := by
    intro h
    subst z
    have : e = f := by rw [hepair, hfpair]
    exact hef this
  rw [hepair, hfpair, labeledCompletePairColor_pair π hyx.symm,
    labeledCompletePairColor_pair π hzx.symm]
  exact labelCycColor13_left_proper π x y z hyz

/-- Convert a labeled cyclic certificate into the weaker compatible pair-coloring
certificate. -/
theorem compatiblePairColoringCertificate_of_labeled
    (L : Finset (Finset (Fin 13)))
    (hcert : LabeledRoundRobinCertificate L) :
    CompatiblePairColoringCertificate L := by
  classical
  obtain ⟨π, cl, hsafe, hproper⟩ := hcert
  refine ⟨labeledCompletePairColor π, cl, ?_, hproper, ?_⟩
  · intro e he2 f hf2 hef hmeet
    exact labeledCompletePairColor_proper π he2 hf2 hef hmeet
  · intro B hB x hxB y hxy hcolor
    rw [labeledCompletePairColor_pair π hxy] at hcolor
    have hpartner : y = labeledCyclicPartner13 π (cl B) x := by
      have hp : labelCycColor13 π x y =
          labelCycColor13 π x (labeledCyclicPartner13 π (cl B) x) := by
        rw [hcolor, labelCycColor13_partner]
      by_cases hp2 : y = labeledCyclicPartner13 π (cl B) x
      · exact hp2
      · have hneproper := labelCycColor13_left_proper π x y
          (labeledCyclicPartner13 π (cl B) x) hp2
        exact False.elim (hneproper hp)
    rcases hsafe B hB x hxB with hloop | ⟨D, hD, hxD, hpD⟩
    · rw [hpartner, hloop] at hxy
      exact False.elim (hxy rfl)
    · refine ⟨D, hD, hxD, ?_⟩
      rw [hpartner]
      exact hpD

/-- Hence the labeled cyclic structural endpoint implies the weaker compatible-pair
structural endpoint. -/
theorem compatiblePairColoringStructuralEndpoint_of_labeled
    (hrr : LabeledRoundRobinStructuralEndpoint) :
    CompatiblePairColoringStructuralEndpoint := by
  intro L S hcore hsize hle5 hlin hcov hsupport hcolor hpv
  exact compatiblePairColoringCertificate_of_labeled L
    (hrr L S hcore hsize hle5 hlin hcov hsupport hcolor hpv)

#print axioms labeledCompletePairColor_proper
#print axioms compatiblePairColoringCertificate_of_labeled
#print axioms compatiblePairColoringStructuralEndpoint_of_labeled

end LabeledToCompatibleBridge
