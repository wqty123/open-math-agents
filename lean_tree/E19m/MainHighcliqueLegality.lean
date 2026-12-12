import E19m.SupportReachability

/-!
Concrete highclique extension legality and its soundness on prefixes of a feasible large
family.  This is the mathematical justification for the cost/support pruning used by the
anchored enumeration certificates.
-/

namespace E19MainHighcliqueLegality

open Finset
open E19SupportReachability

def familyCost (W : Finset (Finset (Fin 13))) : ℕ :=
  ∑ a ∈ W, excessCost a

def familySupport (W : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  W.biUnion id

/-- Legality of adding one large block in the exact-support anchored enumeration. -/
def LegalHighclique (T : ℕ) (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  3 ≤ B.card ∧ B.card ≤ 5 ∧
  (∀ U ∈ W, (B ∩ U).card ≤ 1) ∧
  familyCost (insert B W) ≤ 23 ∧
  (familySupport (insert B W)).card ≤ T ∧
  T ≤ (familySupport (insert B W)).card +
    3 * ((23 - familyCost (insert B W)) / 2)

theorem familySupport_subset_of_subset
    {W H : Finset (Finset (Fin 13))} (h : W ⊆ H) :
    familySupport W ⊆ familySupport H := by
  intro z hz
  rw [familySupport, Finset.mem_biUnion] at hz
  rw [familySupport, Finset.mem_biUnion]
  obtain ⟨B,hB,hzB⟩ := hz
  exact ⟨B,h hB,hzB⟩

/-- Every still-unused block of a feasible large family is legal against every prefix of that
family not already containing it.  The important support lower bound is not a heuristic: it is
forced by the fact that the remaining blocks must complete support `T` within the global cost
budget. -/
theorem legalHighclique_of_large_prefix
    (Hlarge : Finset (Finset (Fin 13))) (T : ℕ)
    (hsize : ∀ a ∈ Hlarge, 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : familyCost Hlarge ≤ 23)
    (hsupport : (familySupport Hlarge).card = T)
    (hlinH : ∀ a ∈ Hlarge, ∀ b ∈ Hlarge, a ≠ b → (a ∩ b).card ≤ 1)
    (W : Finset (Finset (Fin 13))) (hW : W ⊆ Hlarge)
    (B : Finset (Fin 13)) (hBH : B ∈ Hlarge) (hBW : B ∉ W) :
    LegalHighclique T W B := by
  classical
  let W1 := insert B W
  have hW1sub : W1 ⊆ Hlarge := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hBH
    · exact hW hx
  have hsizeB := hsize B hBH
  have hlin : ∀ U ∈ W, (B ∩ U).card ≤ 1 := by
    intro U hU
    have hUH : U ∈ Hlarge := hW hU
    have hne : B ≠ U := by
      intro hEq
      subst U
      exact hBW hU
    exact hlinH B hBH U hUH hne
  have hcostW1 : familyCost W1 ≤ 23 := by
    have hle : familyCost W1 ≤ familyCost Hlarge := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hW1sub
      intro x hxH hxnot
      exact Nat.zero_le _
    exact le_trans hle hcost
  have hsupW1 : (familySupport W1).card ≤ T := by
    have hsub := familySupport_subset_of_subset hW1sub
    have hcard := Finset.card_le_card hsub
    omega
  have hreach : T ≤ (familySupport W1).card +
      3 * ((23 - familyCost W1) / 2) := by
    let add := Hlarge \ W1
    let remaining := 23 - familyCost W1
    have hlo : ∀ a ∈ add, 3 ≤ a.card := by
      intro a ha
      exact (hsize a (Finset.mem_sdiff.mp ha).1).1
    have hhi : ∀ a ∈ add, a.card ≤ 5 := by
      intro a ha
      exact (hsize a (Finset.mem_sdiff.mp ha).1).2
    have hsplitcost : (∑ a ∈ add, excessCost a) + familyCost W1 = familyCost Hlarge := by
      dsimp [add, familyCost]
      exact Finset.sum_sdiff hW1sub
    have hcostadd : ∑ a ∈ add, excessCost a ≤ remaining := by
      dsimp [remaining]
      omega
    have hunion : W1 ∪ add = Hlarge := by
      dsimp [add]
      exact Finset.union_sdiff_of_subset hW1sub
    have htotal : ((W1 ∪ add).biUnion id).card = T := by
      rw [hunion]
      exact hsupport
    have h := support_reaches_with_remaining_budget W1 add remaining T hlo hhi hcostadd htotal
    dsimp [familySupport, remaining] at h ⊢
    exact h
  exact ⟨hsizeB.1,hsizeB.2,hlin,hcostW1,hsupW1,hreach⟩

#print axioms E19MainHighcliqueLegality.legalHighclique_of_large_prefix

end E19MainHighcliqueLegality
