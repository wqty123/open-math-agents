import CriticalSubgraph

namespace E19CriticalTransport

open scoped Classical
open E19CriticalSubgraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def inducedDeleteIso (iso : G ≃g H) (v : V) :
    (G.induce {w | w ≠ v}) ≃g (H.induce {x | x ≠ iso v}) where
  toEquiv := Equiv.subtypeEquiv iso.toEquiv (fun w => by
    constructor
    · intro hne hEq
      exact hne (iso.toEquiv.injective hEq)
    · intro hne hEq
      apply hne
      exact congrArg iso.toEquiv hEq)
  map_rel_iff' := by
    intro a b
    exact RelIso.map_rel_iff iso

#print inducedDeleteIso

theorem colorable_congr_iso (iso : G ≃g H) (k : Nat) :
    G.Colorable k ↔ H.Colorable k := by
  constructor
  · intro h
    obtain ⟨C⟩ := h
    exact ⟨C.comap iso.symm.toHom⟩
  · intro h
    obtain ⟨C⟩ := h
    exact ⟨C.comap iso.toHom⟩

#print axioms colorable_congr_iso

theorem isVertexCritical_of_iso_forward (iso : G ≃g H) {k : Nat}
    (hcrit : E19CriticalSubgraph.IsVertexCritical H k) : E19CriticalSubgraph.IsVertexCritical G k := by
  constructor
  · intro hc
    exact hcrit.1 ((colorable_congr_iso iso k).mp hc)
  · intro v
    have hd := hcrit.2 (iso v)
    exact (colorable_congr_iso (inducedDeleteIso iso v) k).mpr hd

#print axioms isVertexCritical_of_iso_forward

end E19CriticalTransport
