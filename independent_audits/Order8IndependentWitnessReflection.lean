import Order8ComplementCensusOutcome

/-!
# Reflection of independent-six census witnesses

A bitmask scan can encode an independent-six leaf as six distinct vertex labels.  This file
converts that compact witness into the `CriticalComplementOutcome.independent6` constructor.
-/

namespace Order8CriticalCensus

/-- Reflect six distinct complement-independent vertex labels into the census outcome. -/
def criticalOutcome_independent6_of_fn
    (G : SimpleGraph (Fin 8)) (x : Fin 6 → Fin 8)
    (hinj : Function.Injective x)
    (hindep : ∀ a b : Fin 6, a ≠ b → ¬ Gᶜ.Adj (x a) (x b)) :
    CriticalComplementOutcome G := by
  classical
  refine CriticalComplementOutcome.independent6 (Finset.univ.image x) ?_ ?_
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨a,_,rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b,_,rfl⟩
    have hab : a ≠ b := by
      intro h
      exact huv (congrArg x h)
    exact hindep a b hab

#print axioms criticalOutcome_independent6_of_fn

end Order8CriticalCensus
