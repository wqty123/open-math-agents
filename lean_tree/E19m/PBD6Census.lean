import E19m.PBD6Cert

set_option maxRecDepth 10000

/-!
Census completeness theorem extracted from the PBD6 saturation certificate.
-/

open Finset E19Atomic E19AtomicMask E19PBD6Data E19PBD6Sat E19PBD6Cert

namespace E19PBD6Census

abbrev Fam := E19PBD6Sat.Fam

/-- Order-free enumeration induction: if every legal one-block extension of every
represented partial packing is represented up to relabeling, then every partial packing
is represented. -/
theorem reach_packing {ι : Type*} (states : ι → Fam)
    (hstep : ∀ i (e : Fin 6 ≃ Fin 6) W B, states i = img e W → DLegal W B →
      ∃ i' e', states i' = img e' (insert B W))
    {i0 : ι} {e0 : Fin 6 ≃ Fin 6} (hroot : states i0 = img e0 (∅ : Fam))
    (H : Fam)
    (hleg : ∀ W B, W ⊆ H → B ∈ H → B ∉ W → DLegal W B) :
    ∃ i e, states i = img e H := by
  classical
  have key : ∀ S : Fam, S ⊆ H → ∃ i e, states i = img e S := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨i0, e0, hroot⟩
    | @insert B S hB ih =>
      intro hsub
      obtain ⟨i, e, hi⟩ := ih (subset_trans (subset_insert _ _) hsub)
      have hBH : B ∈ H := hsub (mem_insert_self _ _)
      obtain ⟨i', e', h'⟩ := hstep i e _ B hi
        (hleg _ B (subset_trans (subset_insert _ _) hsub) hBH hB)
      exact ⟨i', e', h'⟩
  exact key H subset_rfl

/-- Legality of every new block in a linear family whose blocks all have size at
least two. -/
theorem dlegal_of_family {H : Fam}
    (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∀ W B, W ⊆ H → B ∈ H → B ∉ W → DLegal W B := by
  intro W B hW hB hBW
  refine ⟨hsize B hB, hBW, ?_⟩
  intro U hU
  exact hlinear B hB U (hW hU) (fun h => hBW (h ▸ hU))

def states (i : Fin nodes.length) : Fam := stateOf (nodes.getD i.val [])

theorem root_state : states ⟨0, by decide⟩ = img (Equiv.refl (Fin 6)) (∅ : Fam) := by
  rfl

/-- Every finite linear partial packing of dual blocks is represented, up to an S6
relabeling, by one of the 592 canonical certificate nodes. -/
theorem partial_census (H : Fam)
    (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ i : Fin nodes.length, ∃ e : Fin 6 ≃ Fin 6, states i = img e H := by
  classical
  apply reach_packing states (fun i e W B hw hl => sat_step saturation_cert perms_valid i e W B hw hl)
    root_state H
  exact dlegal_of_family hsize hlinear

#print axioms partial_census

end E19PBD6Census
