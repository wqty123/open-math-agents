import E19m.HighcliqueReachabilitySkeleton
import E19m.HighcliqueLegality

/-!
Concrete highclique reachability interface with the monotone legality hypotheses already
instantiated from exact-cover linearity and the pair-cost budget.
-/

namespace E19ConcreteHighcliqueReachability

open E19HighcliqueReachabilitySkeleton
open E19HighcliqueLegality
open E19HighcliqueCensusTransport

/-- Highclique enumeration reachability for the concrete size/linearity/cost legality predicate.
Unlike the abstract skeleton, this theorem needs no separate `hlegal` assumption: exact-cover
linearity and the global cost budget supply it on every prefix. -/
theorem exists_represented_large_family_of_highclique_enumeration_concrete
    {ι : Type*} (states : ι → Finset (Finset (Fin 13)))
    (hstep : AnchoredInduction.legalStepProp states Legal)
    (hanchors : ∀ ci : Fin 15, ∃ i0 : ι,
      states i0 = coreCanonicalFamily ci)
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ i : ι, ∃ e : Fin 13 ≃ Fin 13,
      states i = (L.filter fun b => 3 ≤ b.card).image (Finset.map e.toEmbedding) := by
  apply exists_represented_large_family_of_highclique_enumeration states Legal hstep hanchors
    L C T hC hsub hsize hcost hsupport hT12 hlinC hpairC
  intro W hW B hB hBW
  exact legal_step_inputs_of_pair_cost_budget L hsize hlinL hcost W hW B
    (Finset.mem_sdiff.mp hB).1 hBW

#print axioms exists_represented_large_family_of_highclique_enumeration_concrete

end E19ConcreteHighcliqueReachability
