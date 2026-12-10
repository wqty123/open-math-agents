import E19m.Bridge
/-!
# Round-robin terminal certificates for order-nine/order-ten critical-core representatives

Kernel-checked proofcert type0 witnesses generated from the independently audited round-robin
coloring data.  Rows store `(vertexPermutation, largeBlockMasks, packedLargeBlockColors)` with
5-bit positions/colors.
-/

open E19Atomic E19AtomicMask

namespace Order9RoundRobinCertificates

/-- Rows are `(vertexPermutation, largeBlockMasks, packedLargeBlockColors)`. -/
def order9Rows : List (Nat × List Nat × Nat) := [
  (8394817739218621793, [15,648,1156,2081,2114,2564,3080,5632,6400], 10006414328074)
]

def allTermOK : Bool :=
  order9Rows.all fun r => termRowOK 13 r.1 r.2.1 r.2.2

set_option maxHeartbeats 20000000 in
/-- Kernel-checkable finite terminal certificate. -/
theorem all_termRowOK : allTermOK = true := by
  decide +kernel

/-- Every stored row has a proper thirteen-coloring on all eligible blocks, including the
uncovered pair completion. -/
theorem colored_of_mem_rows
    {w packed : Nat} {blocks : List Nat}
    (hmem : (w, blocks, packed) ∈ order9Rows) :
    Colored (blocks.toFinset.image (decode 13)) := by
  have hall := all_termRowOK
  simp only [allTermOK, List.all_eq_true] at hall
  have hrow : termRowOK 13 w blocks packed = true := hall (w, blocks, packed) hmem
  exact termRow_sound (by norm_num) hrow

#print axioms all_termRowOK
#print axioms colored_of_mem_rows

end Order9RoundRobinCertificates
