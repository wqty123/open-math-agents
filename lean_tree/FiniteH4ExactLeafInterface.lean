import FiniteH4MasterIntegration

/-!
# Exact finite-H4 leaf interface

This file restates the reduced high-block-count/high-`m` H4 proposition in its upstream
shape and proves it from the three endpoints isolated in `FiniteH4MasterIntegration`.
-/

namespace FiniteH4ExactLeafInterface

open FiniteH4MasterIntegration

/-- The exact upstream finite dense H4 proposition. -/
def FiniteDenseH4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 5) →
  55 ≤ L.card →
  6 ≤ (L.filter fun b => 3 ≤ b.card).card →
  (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
  12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card →
  (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    (∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    20 ≤ S.card ∧
    (∃ e ∈ S, e.card = 2) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∀ v : Fin 13, k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤ 13) →
  (∃ v : Fin 13, 4 ≤ (L.filter fun a => a.card = 2 ∧ v ∈ a).card) →
  (¬ ∃ K bmax : ℕ, 1 ≤ K ∧ 3 ≤ bmax ∧ (∀ a ∈ L, 3 ≤ a.card → a.card ≤ bmax) ∧
    ((L.filter fun a => 3 ≤ a.card).card ≤ K * (2 * K + 1) ∨
      ∀ v : Fin 13, (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ K) ∧
    (∀ b ∈ L, 3 ≤ b.card → 2 * (L.filter fun a => 3 ≤ a.card).card + 2 * K ≤ 13 - b.card + 1) ∧
    (∀ b ∈ L, 3 ≤ b.card →
      (3 * bmax - 4) * ((L.filter fun a => 3 ≤ a.card).card - 1) < (bmax - 1) * (13 - b.card) ∨
      ∀ v : Fin 13, v ∉ b →
        2 * (L.filter fun a => 3 ≤ a.card).card +
          ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a), (a.card - 1) ≤ 13 - b.card + 1)) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The exact finite dense H4 leaf follows from the three remaining endpoints. -/
theorem finiteDenseH4_of_endpoints
    (hhighclique : Order6HighcliqueH4Interface.HighcliqueExactSupportEndpoint)
    (hforward : LowcliqueForwardCompletenessEndpoint)
    (hhighpair : HighPairColorableEndpoint) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  exact color_of_exactH4Input_of_endpoints hhighclique hforward hhighpair L
    ⟨hsize, hmax5, hlin, hcov, hcard55, hm6, hm11, hsupport12, hcore, hpairdeg4, hnosharp⟩

#print axioms finiteDenseH4_of_endpoints

end FiniteH4ExactLeafInterface
