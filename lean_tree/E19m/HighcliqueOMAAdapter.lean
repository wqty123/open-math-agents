import E19m.HighcliqueTerminalEnumerationCertified

/-!
OMA-shaped packaging of the highclique exact-support endpoint.

This file does not change the mathematical interface; it only exposes the conclusion in the
unfolded existential form used by the upstream Erdos19 dense reduction.  This makes the
string-level correspondence with the OMA `H2` colouring consequent explicit.
-/

namespace E19HighcliqueOMAAdapter

open E19HighcliqueTerminalEnumerationCertified E19HighcliqueLegality

theorem oma_style_cover_coloring_highclique_exact_support
    (T : ℕ)
    (L C : Finset (Finset (Fin 13))) (hC : C.card = 6)
    (hsub : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hsizeL : ∀ a ∈ L, 2 ≤ a.card)
    (hlinL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : familyCost (L.filter fun b => 3 ≤ b.card) ≤ 23)
    (hsupport : (familySupport (L.filter fun b => 3 ≤ b.card)).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B →
      (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  exact coverProperColoring_highclique_exact_support
    T L C hC hsub hsizeL hlinL hsize hcost hsupport hT12 hlinC hpairC

#print axioms oma_style_cover_coloring_highclique_exact_support

end E19HighcliqueOMAAdapter
