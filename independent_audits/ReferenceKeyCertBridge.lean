import PlaneRowKeyReflection
import E19m.ReferenceCertCore

namespace ReferenceKeyCertBridge

open PlaneRowKeyReflection
open E19PlaneGeometry E19PlanePermutationBridge E19PlaneCoverageReflection
open E19UnorderedFamilyImageBridge E19ReferenceLaneCoverageBridge E19ReferenceLaneCoverageActiveBridge
open E19SIScanStepInterface

/-- Catalog certification by exact fixed-width state key. -/
def KeyCertified (key : Nat) (F : Finset (Finset (Fin 13))) : Prop :=
  F = familyOfStateKey key

/-- Combine active reference-edge lane reflection with exact state-key catalog identity.

The key equality hypothesis is the only cursor/catalog binding obligation.  No row
ordering or sorting assumption is needed here: the fixed-width key preserves the row-slot
order used by the reference artifact. -/
theorem certOrbitStream_of_active_reference_key {n : ℕ}
    (inp out : Fin n → Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat)
    (ones lane key : Nat) (hones : ones.testBit lane = true) (hn : n ≤ 11)
    (e : Fin 13 ≃ Fin 13) (hperm : PermPlanesAt peq lane e)
    (hfwd : ∀ i : Fin n,
      (coveredByPlane ones (mappedLines inp peq i) out).testBit lane = true)
    (hbwd : ∀ j : Fin n,
      (coveredByPlane ones (out j) (mappedLines inp peq)).testBit lane = true)
    (hkey : key = laneStateKey out lane) :
    CertOrbitStream (KeyCertified key) (activeFamilyAt inp lane) := by
  have href := active_reference_family_eq_of_coverage_planes inp out peq ones lane hones e hperm hfwd hbwd
  have houtkey : familyOfStateKey key = activeFamilyAt out lane := by
    rw [hkey]
    exact familyOfStateKey_laneStateKey out lane hn
  refine ⟨familyOfStateKey key, rfl, e, ?_⟩
  exact houtkey.trans href

#print axioms certOrbitStream_of_active_reference_key

end ReferenceKeyCertBridge
