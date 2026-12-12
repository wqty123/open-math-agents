import E19m.SICorrectness

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19CertifiedCoverageDAG

abbrev Fam := Finset (Finset (Fin 13))

/-- Predicate form of rooted scan-certified coverage.

Unlike an enumeration of state constants, this interface does not prescribe how
certified states are represented.  `Cert` may be implemented by subtype proof
constants, a compressed batch certificate, a trie, or any other kernel-side
encoding.  The mathematical requirement is only local scan closure. -/
theorem si_reach_of_scanClosed_predicate
    (Cert : Fam → Prop)
    (hscan : ∀ W, Cert W → ∀ B,
      E19InvariantSignatureDeletion.SigGood E19SIExactKey.sikey W B →
      ∃ child : Fam, Cert child ∧
        ∃ π : Fin 13 ≃ Fin 13, child = img π (insert B W))
    (hrootcert : Cert (∅ : Fam)) :
    ∀ H, E19WeightedDegreeDeletion.ValidFam H →
      ∃ W : Fam, Cert W ∧ ∃ e : Fin 13 ≃ Fin 13, W = img e H := by
  let Good := E19InvariantSignatureDeletion.SigGood E19SIExactKey.sikey
  let CIdx := { W : Fam // Cert W }
  let states : CIdx → Fam := fun i => i.1
  have hscan' : ∀ i : CIdx, ∀ B, Good (states i) B →
      ∃ j : CIdx, ∃ π : Fin 13 ≃ Fin 13,
        states j = img π (insert B (states i)) := by
    intro i B h
    obtain ⟨child, hcert, π, hchild⟩ := hscan i.1 i.2 B h
    exact ⟨⟨child, hcert⟩, π, hchild⟩
  have hroot : states ⟨∅, hrootcert⟩ = img (Equiv.refl (Fin 13)) (∅ : Fam) := by
    unfold states img
    simp
  intro H hvalid
  obtain ⟨i, e, hi⟩ := E19SICorrectness.si_dvfec_reach states hscan'
    (i0 := ⟨∅, hrootcert⟩) (e0 := Equiv.refl (Fin 13)) hroot H hvalid
  exact ⟨i.1, i.2, e, hi⟩

#print axioms si_reach_of_scanClosed_predicate

end E19CertifiedCoverageDAG
