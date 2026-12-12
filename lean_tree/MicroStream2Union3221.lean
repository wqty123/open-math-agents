import SizeInterSatInterface

/-!
v2 stream micro on real parent 3221: two internal scanpass edges to the same
canonical target 18556 — cand 228 through a nonidentity permutation (index 1) and
cand 340 through identity (index 0).  The witness stream stores only the two
permutation indices `[1, 0]`; both child row lists are derived by the checker.
-/

namespace MicroStream2

def BS : List Nat := [7,56,73,145,289,394]
def CHILD : List Nat := [7,56,73,145,289,340,394]
def PERMS : List Nat := [14242959524133701664, 0xc5a9274188518820]
def MEM : List Nat → Bool := fun x => decide (x = BS) || decide (x = CHILD)
def NODES : List (List Nat × List Nat) := [(BS, [1, 0]), (CHILD, [])]

open SizeInterSat E19Atomic E19AtomicMask E19Sat SizeInterMaskCompute MaskValidReflect SizeInterScanSemantics BiglineFamilyBasic

set_option maxRecDepth 100000 in
theorem microsat2 : satOKScanStream2 (candCost (candList [])) PERMS MEM NODES = true := by
  decide

theorem microhmem2 : ∀ bs, MEM bs = true → ∃ ws, (bs, ws) ∈ NODES := by
  intro bs hb
  simp only [MEM, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with hb | hb
  · subst hb
    exact ⟨[1, 0], by simp [NODES]⟩
  · subst hb
    exact ⟨[], by simp [NODES]⟩

theorem microhperm2 : PERMS.all (permOK 13) = true := by decide

/-- The v2 coverage instance on real internal edges. -/
theorem microcover2 : ∀ R x, CatalogCertifiedMasks MEM R → ScanInsertionOK R x →
    PermutationNoOmission.CertOrbit (MaskCertifiedUnion MEM terminalRowOK) (insert x R) :=
  scanInsertionCoverage_of_satOKScanStream2_union microsat2 microhperm2 microhmem2

theorem microvalid2 : ∀ R, MaskCertifiedUnion MEM terminalRowOK R → ValidBigline R :=
  validBigline_of_unionCertifiedScanStream2 microsat2 microhmem2

#print axioms microsat2
#print axioms microcover2
#print axioms microvalid2

end MicroStream2
