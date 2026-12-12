import ReferenceLaneCoverageBridge

namespace E19ReferenceLaneCoverageActiveBridge

open E19PlaneGeometry E19PlanePermutationBridge E19PlaneCoverageReflection
open E19UnorderedFamilyImageBridge E19ReferenceLaneCoverageBridge

/-- Active rows only: zero bitplanes are padding artifacts, not mathematical lines. -/
def activeFamilyAt {n : ℕ} (lines : Fin n → Fin 13 → Nat) (lane : Nat) :
    Finset (Finset (Fin 13)) :=
  (familyAt lines lane).erase ∅

theorem erase_empty_img {W : Finset (Finset (Fin 13))} (e : Fin 13 ≃ Fin 13) :
    (img e W).erase ∅ = img e (W.erase ∅) := by
  ext A
  unfold img
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · intro h
    rcases h with ⟨hAne, B, hBW, hBA⟩
    have hBne : B ≠ ∅ := by
      intro hBempty
      subst B
      simp at hBA
      exact hAne hBA.symm
    exact ⟨B, ⟨hBne, hBW⟩, hBA⟩
  · intro h
    rcases h with ⟨B, hBer, hBA⟩
    rcases hBer with ⟨hBne, hBW⟩
    refine ⟨?_, B, hBW, hBA⟩
    intro hAempty
    apply hBne
    rw [hAempty] at hBA
    exact Finset.map_eq_empty.mp hBA


/- Placeholder-free active reflection is below; the previous proof is intentionally kept
small and direct. -/

/-- Active-family version of lane-level reference reflection.  Padding rows may be
present in the bitplane inputs, but they are erased before entering family semantics. -/
theorem active_reference_family_eq_of_coverage_planes {n : ℕ}
    (inp out : Fin n → Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat)
    (ones lane : Nat) (hones : ones.testBit lane = true)
    (e : Fin 13 ≃ Fin 13) (hperm : PermPlanesAt peq lane e)
    (hfwd : ∀ i : Fin n,
      (coveredByPlane ones (mappedLines inp peq i) out).testBit lane = true)
    (hbwd : ∀ j : Fin n,
      (coveredByPlane ones (out j) (mappedLines inp peq)).testBit lane = true) :
    activeFamilyAt out lane = img e (activeFamilyAt inp lane) := by
  unfold activeFamilyAt
  have h := reference_family_eq_of_coverage_planes inp out peq ones lane hones e hperm hfwd hbwd
  rw [h]
  exact erase_empty_img e

#print axioms active_reference_family_eq_of_coverage_planes

end E19ReferenceLaneCoverageActiveBridge
