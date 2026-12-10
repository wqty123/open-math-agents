import E19m.PBD6Census
import E19m.PBD6Exact

/-!
End-to-end PBD6 exact-cover census: every linearly pair-disjoint finite family of
size-at-least-two dual blocks which covers every label pair is S6-equivalent to one of
the ten canonical exact-cover nodes.
-/

open Finset E19Atomic E19AtomicMask E19PBD6Data E19PBD6Sat E19PBD6Census E19PBD6Exact

namespace E19PBD6ExactCensus

theorem exact_rows_validation : exactRowsOK nodes exactIndices = true := by
  decide +kernel

theorem exact_census (H : E19PBD6Sat.Fam)
    (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hcover : PairComplete H) :
    ∃ i : Fin nodes.length, ∃ e : Fin 6 ≃ Fin 6,
      states i = img e H ∧ i.val ∈ exactIndices := by
  classical
  obtain ⟨i, e, hie⟩ := partial_census H hsize hlinear
  refine ⟨i, e, hie, ?_⟩
  have hpcimg : PairComplete (img e H) := pairComplete_img e hcover
  have hpcstate : PairComplete (stateOf (nodes.getD i.val [])) := by
    change PairComplete (states i)
    rw [hie]
    exact hpcimg
  have hcov : coversAll (nodes.getD i.val []) = true := coversAll_complete hpcstate
  exact exactRowsOK_sound exact_rows_validation i.isLt hcov

#print axioms exact_census
#print axioms exact_rows_validation

end E19PBD6ExactCensus
