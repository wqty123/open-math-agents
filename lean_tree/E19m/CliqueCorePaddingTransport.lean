import E19m.CliqueCorePermutation
import E19m.PBD6TransportRelabel

namespace E19CliqueCoreRepresentatives

open E19PBD6TransportRelabel

def vecOfList (l : List ℕ) : Fin 6 → ℕ := fun j => l.getD j.val 0

theorem core_actPad_eq_padPullback (ci : Fin 15) :
    vecOfList (actPad (privateCountList (coreBlocks ci)) (corePerm ci.val)) =
      padPullback (fun i => (E19IncidencePBD.privateVertices (coreBlocks ci) i).card)
        (inputToCanonical ci).symm := by
  funext j
  fin_cases ci <;> fin_cases j <;> rfl

theorem core_private_pullback_counts (ci : Fin 15) :
    padPullback (fun i => (E19IncidencePBD.privateVertices (coreBlocks ci) i).card)
        (inputToCanonical ci).symm =
      vecOfList (coreRepPad ci.val) := by
  rw [← core_actPad_eq_padPullback ci]
  rw [core_private_padding_match ci]

#print axioms core_private_pullback_counts
end E19CliqueCoreRepresentatives
