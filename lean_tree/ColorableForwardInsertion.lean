import E19m.LowcliqueForwardReflection

/-!
# Forward insertion viability for the five-colorable lane

Unlike the vertex-critical lowclique lane, prefixes of a five-colorable completion do not
need a connectedness/spanning-tree argument: every subfamily is automatically five-colorable,
cost-bounded and target-viable.  Hence an arbitrary insertion order already satisfies the
semantic smart-viability predicate.  The hard remaining part is only reflection/no-omission
of the concrete canonical generator, not existence of a viable insertion order.
-/

namespace ColorableForwardInsertion

open Finset
open scoped Classical
open E19E2E
open E19Sat
open E19LowcliqueForwardReflection

/-- Semantic viability of a prefix in the colorable forward enumeration.  The last clause is
exactly the cost-based exact-support horizon already used by target viability. -/
def ColorableForwardViable (W : Fam) : Prop :=
  W.card ≤ 11 ∧ costF W ≤ 23 ∧ ColorableK W 5 ∧
    12 ≤ (W.biUnion id).card + 3 * ((23 - costF W) / 2)

/-- Every subfamily of a feasible five-colorable completion is viable. -/
theorem colorableForwardViable_of_subset_completion {W H : Fam}
    (hWH : W ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcard : H.card ≤ 11) (hcost : costF H ≤ 23)
    (hcol : ColorableK H 5)
    (hsupport : 12 ≤ (H.biUnion id).card) :
    ColorableForwardViable W := by
  have hWcard : W.card ≤ 11 := (Finset.card_le_card hWH).trans hcard
  have hWcost : costF W ≤ 23 := by
    have hle : costF W ≤ costF H := Finset.sum_le_sum_of_subset hWH
    omega
  have hWcol : ColorableK W 5 := colorable_subset hWH hcol
  have hhoriz := support_horizon_of_completion hWH hsz hcost
  exact ⟨hWcard, hWcost, hWcol, hsupport.trans hhoriz⟩

/-- If every subfamily of `H` is viable, then the enumeration order induced by finset
insertion itself gives a valid forward path from the empty root. -/
theorem buildPath_from_empty_of_all_subsets_viable
    {V : Fam → Prop} (H : Fam) (hv : ∀ W, W ⊆ H → V W) :
    BuildPathFrom V ∅ H := by
  classical
  induction H using Finset.induction_on with
  | empty =>
      exact BuildPathFrom.root (hv ∅ (Finset.empty_subset _))
  | @insert A W hAW ih =>
      have hsub : ∀ X, X ⊆ W → V X := fun X hX => hv X (fun x hx => Finset.mem_insert_of_mem (hX hx))
      have hpath : BuildPathFrom V ∅ W := ih hsub
      have hins : V (insert A W) := hv (insert A W) Finset.Subset.rfl
      exact BuildPathFrom.insert hpath hAW hins

/-- Concrete forward insertion path for every feasible five-colorable target family. -/
theorem buildColorableForwardPath
    (H : Fam)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcard : H.card ≤ 11) (hcost : costF H ≤ 23)
    (hcol : ColorableK H 5)
    (hsupport : 12 ≤ (H.biUnion id).card) :
    BuildPathFrom ColorableForwardViable ∅ H :=
  buildPath_from_empty_of_all_subsets_viable H fun _W hWH =>
    colorableForwardViable_of_subset_completion hWH hsz hcard hcost hcol hsupport

#print axioms colorableForwardViable_of_subset_completion
#print axioms buildPath_from_empty_of_all_subsets_viable
#print axioms buildColorableForwardPath

end ColorableForwardInsertion
