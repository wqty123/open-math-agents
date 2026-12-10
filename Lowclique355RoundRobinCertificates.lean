import Order9RoundRobinCertificates
import Order10RoundRobinCertificates
import Order11RoundRobinCertificates
import LowcliqueExtensionRoundRobinCertificates

/-!
# Unified kernel certificates for the 355 lowclique terminal rows

This file only combines the already kernel-checked critical-row certificates
`1 + 91 + 149` with the canonical one-triple extension rows `52 + 62`.
-/

namespace Lowclique355RoundRobinCertificates

open E19Atomic E19AtomicMask

/-- Unified catalog membership: order9, order10, order11 critical rows, or one of the
canonical one-triple extension rows. -/
def IsLowclique355Row (r : Nat × List Nat × Nat) : Prop :=
  r ∈ Order9RoundRobinCertificates.order9Rows ∨
  r ∈ Order10RoundRobinCertificates.order10Rows ∨
  r ∈ Order11RoundRobinCertificates.order11Rows ∨
  r ∈ LowcliqueExtensionRoundRobinCertificates.lowcliqueExtensionRows

/-- Every row in the unified 355-row catalog has a proper thirteen-coloring on all eligible
blocks, including the uncovered pair completion. -/
theorem colored_of_mem_lowclique355Rows
    {w packed : Nat} {blocks : List Nat}
    (hmem : IsLowclique355Row (w, blocks, packed)) :
    Colored (blocks.toFinset.image (decode 13)) := by
  rcases hmem with h9 | h10 | h11 | hext
  · exact Order9RoundRobinCertificates.colored_of_mem_rows h9
  · exact Order10RoundRobinCertificates.colored_of_mem_rows h10
  · exact Order11RoundRobinCertificates.colored_of_mem_order11Rows h11
  · exact LowcliqueExtensionRoundRobinCertificates.colored_of_mem_lowcliqueExtensionRows hext

#print axioms colored_of_mem_lowclique355Rows

end Lowclique355RoundRobinCertificates
