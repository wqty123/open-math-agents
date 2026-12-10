import E19m.CorePaddingBridge
import E19m.SupportReachability
import E19m.LinearCoverCost
import E19m.CliqueExtraction

/-!
Exact-support reachability interface for six-block high-clique cores.

This connects the global excess-cost budget of a linear exact cover to the half-cost support
gain used by the anchored exact-support enumeration.
-/

namespace E19CoreExactSupport

open scoped Classical
open E19SupportReachability E19LinearCoverCost E19CliqueExtraction

/-- If a six-block core sits inside the large blocks of an exact linear cover whose total
support has `T` vertices, then the half-cost remaining budget must suffice to reach `T`. -/
theorem core_support_reaches_target
    (L C : Finset (Finset (Fin 13))) (T : ℕ)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T) :
    T ≤ (C.biUnion id).card +
      3 * ((23 - ∑ a ∈ C, (a.card.choose 2 - 1)) / 2) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let add := L3 \ C
  have hsplit : C ∪ add = L3 := by
    dsimp [add]
    exact Finset.union_sdiff_of_subset hsub
  have htotal : ((C ∪ add).biUnion id).card = T := by
    rw [hsplit]
    exact hsupport
  have haddcost : ∑ a ∈ add, excessCost a ≤
      23 - ∑ a ∈ C, (a.card.choose 2 - 1) := by
    dsimp [add, excessCost]
    exact remaining_excess_cost_le L C hsub hcost
  have hlo : ∀ a ∈ add, 3 ≤ a.card := by
    intro a ha
    have haL : a ∈ L3 := (Finset.mem_sdiff.mp ha).1
    exact (hsize a haL).1
  have hhi : ∀ a ∈ add, a.card ≤ 5 := by
    intro a ha
    have haL : a ∈ L3 := (Finset.mem_sdiff.mp ha).1
    exact (hsize a haL).2
  exact support_reaches_with_remaining_budget C add
    (23 - ∑ a ∈ C, (a.card.choose 2 - 1)) T hlo hhi haddcost htotal

#print axioms E19CoreExactSupport.core_support_reaches_target

/-- The same reachability inequality transported to the indexed enumeration of a six-clique. -/
theorem enumSix_support_reaches_target
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T) :
    T ≤ ((Finset.univ : Finset (Fin 6)).biUnion fun i => enumSix C hC i).card +
      3 * ((23 - ∑ i : Fin 6, ((enumSix C hC i).card.choose 2 - 1)) / 2) := by
  have hreach := core_support_reaches_target L C T hsub hsize hcost hsupport
  have hsup : ((Finset.univ : Finset (Fin 6)).biUnion fun i => enumSix C hC i) =
      C.biUnion id := biUnion_enumSix_univ_eq C hC
  have hsum : ∑ i : Fin 6, ((enumSix C hC i).card.choose 2 - 1) =
      ∑ a ∈ C, (a.card.choose 2 - 1) := by
    exact sum_enumSix_eq_sum C hC fun a => a.card.choose 2 - 1
  rwa [hsup, hsum]

#print axioms E19CoreExactSupport.enumSix_support_reaches_target


/-- Packaged exact-support viability for an indexed six-clique core.  Apart from the exact-cover
linearity/cost/support hypotheses, the only census-specific input is the incidence-type match
`hinc`; the core representative certificate is responsible for supplying it. -/
theorem viable_enumSix_of_census
    (L C : Finset (Finset (Fin 13))) (ty T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hty : ty < 10)
    (hinc : E19IncidencePBD.incTypes (enumSix C hC) = E19PaddingClassify.designFinset ty) :
    E19PaddingClassify.viable (E19PaddingClassify.designOf ty)
      (E19CorePaddingBridge.degList ty)
      (E19CorePaddingBridge.privatePad (enumSix C hC)) = true := by
  let A := enumSix C hC
  have hlinA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).card ≤ 1 := by
    dsimp [A]
    exact enumSix_linear C hC hlinC
  have hsizeA : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5 := by
    intro i
    have hmem : A i ∈ L.filter (fun b => 3 ≤ b.card) := by
      dsimp [A]
      exact hsub (enumSix_mem C hC i)
    exact hsize (A i) hmem
  have hreachT := enumSix_support_reaches_target L C T hC hsub hsize hcost hsupport
  have hreach2 : T ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2) := by
    change T ≤ (((Finset.univ : Finset (Fin 6)).biUnion fun i => enumSix C hC i).card) +
      3 * ((23 - ∑ i : Fin 6, ((enumSix C hC i).card.choose 2 - 1)) / 2)
    exact hreachT
  have hreach : 12 ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2) := by
    omega
  have hcostA : ∑ i : Fin 6, ((A i).card.choose 2 - 1) ≤ 23 := by
    have hsum : ∑ i : Fin 6, ((A i).card.choose 2 - 1) =
        ∑ a ∈ C, (a.card.choose 2 - 1) := by
      dsimp [A]
      exact sum_enumSix_eq_sum C hC fun a => a.card.choose 2 - 1
    rw [hsum]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
      hcost
  have hsupA : (E19IncidencePBD.support6 A).card ≤ 13 := by
    exact Finset.card_le_univ _
  exact E19CorePaddingBridge.viable_privatePad_true A ty hlinA hty hinc hsizeA hcostA hsupA hreach

#print axioms E19CoreExactSupport.viable_enumSix_of_census


/-- Every geometric six-clique core matching the PBD census has its private-padding vector in
one of the fifteen tabulated padding orbits.  This is the exact geometric input form of the
finite padding classification theorem. -/
theorem exists_enumSix_padding_witness
    (L C : Finset (Finset (Fin 13))) (ty T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hty : ty < 10)
    (hinc : E19IncidencePBD.incTypes (enumSix C hC) = E19PaddingClassify.designFinset ty) :
    ∃ perm rep : List ℕ,
      List.Perm perm [0,1,2,3,4,5] ∧
      List.Perm ((E19PaddingClassify.designOf ty).map
        (E19PaddingClassify.imageMask perm)) (E19PaddingClassify.designOf ty) ∧
      E19PaddingClassify.actPad
        (E19CorePaddingBridge.privatePad (enumSix C hC)) perm = rep ∧
      rep ∈ E19PaddingClassify.repsOf ty := by
  let A := enumSix C hC
  have hviable := viable_enumSix_of_census L C ty T hC hsub hsize hcost hsupport
    hT12 hlinC hty hinc
  have hlinA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).card ≤ 1 := by
    dsimp [A]
    exact enumSix_linear C hC hlinC
  have hsizeA : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5 := by
    intro i
    have hmem : A i ∈ L.filter (fun b => 3 ≤ b.card) := by
      dsimp [A]
      exact hsub (enumSix_mem C hC i)
    exact hsize (A i) hmem
  have hbounds := E19CorePaddingBridge.privatePad_bounds_semantic A ty hlinA hty hinc hsizeA
  have hlen : (E19CorePaddingBridge.privatePad A).length = 6 := by
    simp [E19CorePaddingBridge.privatePad]
  exact E19PaddingClassify.exists_padding_witness_semantic ty
    (E19CorePaddingBridge.privatePad A) hty hlen hbounds hviable

#print axioms E19CoreExactSupport.exists_enumSix_padding_witness

end E19CoreExactSupport
