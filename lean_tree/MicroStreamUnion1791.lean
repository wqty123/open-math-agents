import SizeInterSatInterface

/-!
End-to-end micro instance of the production stream architecture on real parent
1791 (K6, 5 scanpassing candidates, all terminal cost-23).  The stream format
stores zero witness bits for terminal edges: `WS = []`, and every passing child
is derived locally as `b :: bs` and validated by `terminalRowOK`.
-/

namespace MicroStreamUnion

def BS : List Nat := [7,56,74,193,402,777]
def PERMS : List Nat := [14242959524133701664]
def MEM : List Nat → Bool := fun x => decide (x = BS)
def NODES : List (List Nat × List (Nat × List Nat)) := [(BS, [])]

open SizeInterSat E19Atomic E19AtomicMask E19Sat SizeInterMaskCompute MaskValidReflect SizeInterScanSemantics BiglineFamilyBasic

set_option maxRecDepth 100000 in
theorem microsat : satOKScanStream (candCost (candList [])) PERMS MEM NODES = true := by
  decide

theorem microhmem : ∀ bs, MEM bs = true → ∃ ws, (bs, ws) ∈ NODES := by
  intro bs hb
  simp only [MEM, decide_eq_true_eq] at hb
  subst hb
  exact ⟨[], by simp [NODES]⟩

theorem microhperm : PERMS.all (permOK 13) = true := by decide

/-- The coverage instance: every scan-passing insertion into any catalog-certified
state (here just parent 1791) reaches the union catalog. -/
theorem microcover : ∀ R x, CatalogCertifiedMasks MEM R → ScanInsertionOK R x →
    PermutationNoOmission.CertOrbit (MaskCertifiedUnion MEM terminalRowOK) (insert x R) :=
  scanInsertionCoverage_of_satOKScanStream_union microsat microhperm microhmem

/-- Union-certified rows are semantically valid, with no extra hypothesis. -/
theorem microvalid : ∀ R, MaskCertifiedUnion MEM terminalRowOK R → ValidBigline R :=
  validBigline_of_unionCertifiedScanStream microsat microhmem

#print axioms microsat
#print axioms microcover
#print axioms microvalid

end MicroStreamUnion
