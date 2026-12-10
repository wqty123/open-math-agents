import Lowclique355RoundRobinCertificates

/-!
# Unified 355-row lowclique terminal transport

Once completeness/classification identifies the large-block family with a vertex-relabelled row of
the unified 355-row catalog, this file produces the full proper coloring.
-/

namespace Lowclique355RoundRobinH4Interface

open E19Atomic E19AtomicMask
open Lowclique355RoundRobinCertificates

/-- Post-classification transport for the unified 355-row lowclique terminal catalog. -/
theorem color_of_lowclique355_certified_row_reached
    (H : Finset (Finset (Fin 13)))
    (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    {w packed : Nat} {blocks : List Nat}
    (hmem : IsLowclique355Row (w, blocks, packed))
    (e : Fin 13 ≃ Fin 13)
    (hreached : blocks.toFinset.image (decode 13) =
      (H.filter fun A => 3 ≤ A.card).image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let Row := {r : Nat × List Nat × Nat // IsLowclique355Row r}
  let states : Row → Finset (Finset (Fin 13)) := fun r => r.1.2.1.toFinset.image (decode 13)
  have colored : ∀ r : Row, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      eligible (states r) A → eligible (states r) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
    intro r
    exact colored_of_mem_lowclique355Rows r.2
  exact E19AtomicMask.color_of_reached states colored H hsize hlinear
    ⟨⟨(w, blocks, packed), hmem⟩, e, hreached⟩

#print axioms color_of_lowclique355_certified_row_reached

end Lowclique355RoundRobinH4Interface
