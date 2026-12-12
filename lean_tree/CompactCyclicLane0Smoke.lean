import E19m.Bridge

namespace CompactCyclicLane0Smoke
open E19AtomicMask

def row0blocks : List Nat := [7, 25, 97, 385, 1537, 6145]
def row0perm : Nat := 2631380061962731912
def row0packed : Nat := 374482028

set_option maxRecDepth 10000000 in
theorem row0_termRowOK : termRowOK 13 row0perm row0blocks row0packed = true := by
  decide +kernel

theorem row0_colored : Colored (row0blocks.toFinset.image (decode 13)) :=
  termRow_sound (n:=13) (w:=row0perm) (packed:=row0packed) (blocks:=row0blocks) (by decide) row0_termRowOK

#print axioms row0_colored
end CompactCyclicLane0Smoke
