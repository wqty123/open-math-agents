import ScalarExactCoverReflection
import Order8ScalarKernelCert
import Order8SemanticInstance

/-!
# Scalar-weighted order-8 semantic instance

This file instantiates the scalar-only exact-cover interface.  The scalar weight is a
necessary linear consequence of the exact aggregate shape-count vector; unlike the packed
interface, no digitwise shape vector or no-carry invariant is part of the semantics.
-/

namespace Order8ScalarSemanticReflection

open Order8BitDFS ScalarExactCoverReflection

/-- Scalar-weighted exact-cover problem for one order-8 exceptional aggregate row. -/
def scalarOrder8Problem (target : Nat) : Problem (Fin 23) (Fin 79) where
  edgeSet c := Order8SemanticReflection.edgeSetOfMask (candEdges.getD c.val 0)
  weight c := ScalarTreeScan.candScalarShape.getD c.val 0
  target := target
  edge_nonempty := by
    intro c
    fin_cases c <;> decide

/-- Monotone scalar viability filter. -/
def scalarOrder8Viable (target : Nat) (st : State (Fin 23)) (c : Fin 79) : Bool :=
  capViable (scalarOrder8Problem target) st c

/-- Scalar viability is sound for every exact-cover completion. -/
theorem scalarOrder8ViableSound (target : Nat) :
    ViableSound (scalarOrder8Problem target) (scalarOrder8Viable target) := by
  intro st T c hcomp hcT
  exact capViableSound (scalarOrder8Problem target) st T c hcomp hcT

#print axioms scalarOrder8ViableSound
#print axioms scalarOrder8Problem

end Order8ScalarSemanticReflection
