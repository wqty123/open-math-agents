import TerminalCertCompletionBridge

namespace CyclicCompletionLane0

open E19AtomicMask TerminalCertCompletionBridge

def row0blocks : List Nat := [7, 56, 73, 448, 1537, 6145]
def row0perm : Nat := 1382608670968587426
def row0packed : Nat := 247668769

set_option maxRecDepth 10000000 in
theorem row0_termRowOK : termRowOK 13 row0perm row0blocks row0packed = true := by
  decide +kernel

theorem row0_colored : Colored (row0blocks.toFinset.image (decode 13)) :=
  termRow_sound (n:=13) (w:=row0perm) (packed:=row0packed) (blocks:=row0blocks) (by decide) row0_termRowOK

theorem row0_completeBlocks_properColoring :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (E19Split.completeBlocks 13 row0blocks).toFinset.image (decode 13) →
      B ∈ (E19Split.completeBlocks 13 row0blocks).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_colored_largeFamily (large:=row0blocks) (by decide) row0_colored

#print axioms row0_completeBlocks_properColoring
end CyclicCompletionLane0
