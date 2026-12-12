import E19m.AnchoredReachability
import E19m.HighcliqueLegality
import E19m.AnchoredCoordinateLifting

/-!
Monotonicity interface for anchored legality: a saturation certificate checked for a weaker
executable legality predicate automatically covers every mathematically stronger legality
predicate.  This is the direction needed for the bitstream verifier, whose executable test does
not evaluate the support-reachability conjuncts of `LegalHighclique`.
-/

namespace E19AnchoredLegalityMonotonicity

/-- If every weakly-legal one-step extension is represented, then every strongly-legal
extension is represented too, whenever strong legality implies weak legality. -/
theorem legalStepProp_of_imp {n : ℕ} {ι : Type*}
    (states : ι → Finset (Finset (Fin n)))
    (Strong Weak : Finset (Finset (Fin n)) → Finset (Fin n) → Prop)
    (himp : ∀ W B, Strong W B → Weak W B)
    (hweak : AnchoredInduction.legalStepProp states Weak) :
    AnchoredInduction.legalStepProp states Strong := by
  intro i W e hstate B hstrong
  exact hweak i W e hstate B (himp W B hstrong)

open E19HighcliqueLegality

/-- The executable bitstream legality test: size 3–5, pairwise linearity, and the cumulative
cost bound.  It deliberately omits support queries. -/
def QuickLegalHighclique (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  3 ≤ B.card ∧ B.card ≤ 5 ∧
    (∀ U ∈ W, (B ∩ U).card ≤ 1) ∧
    familyCost (insert B W) ≤ 23

/-- Semantic highclique legality implies the executable bitstream legality test.  The omitted
support upper/lower conjuncts are sound mathematical strengthening, not conditions that the
certificate must enumerate. -/
theorem quickLegalHighclique_of_legalHighclique
    (T : ℕ) (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (h : LegalHighclique T W B) :
    QuickLegalHighclique W B := by
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

/-- Consequently a bitstream saturation proof for `QuickLegalHighclique` yields the
`legalStepProp` needed by the concrete highclique skeleton. -/
theorem legalStepProp_highclique_of_quick
    {ι : Type*} (states : ι → Finset (Finset (Fin 13))) (T : ℕ)
    (hquick : AnchoredInduction.legalStepProp states QuickLegalHighclique) :
    AnchoredInduction.legalStepProp states (LegalHighclique T) :=
  legalStepProp_of_imp states (LegalHighclique T) QuickLegalHighclique
    (quickLegalHighclique_of_legalHighclique T) hquick

#print axioms legalStepProp_highclique_of_quick


open E19AnchoredCoordinateLifting

/-- Canonical saturation checked for the executable quick predicate implies canonical saturation
for the full semantic highclique predicate. -/
theorem canonicalStepProp_highclique_of_quick
    {ι : Type*} (states : ι → Finset (Finset (Fin 13))) (T : ℕ)
    (hquick : canonicalStepProp states QuickLegalHighclique) :
    canonicalStepProp states (LegalHighclique T) := by
  intro i B hlegal hnot
  exact hquick i B (quickLegalHighclique_of_legalHighclique T (states i) B hlegal) hnot



end E19AnchoredLegalityMonotonicity
