import E19m.SIExactKey
import E19m.SizeInterMaximality
import E19m.SIMaximalEquivalence

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality E19InvariantSignatureDeletion

namespace E19SIScanToSigGood

abbrev Fam := Finset (Finset (Fin 13))

/-- Artifact-level executable scan predicate for one fresh candidate insertion. -/
def SIScanInsertionOK (R : Fam) (x : Finset (Fin 13)) : Prop :=
  x ∉ R ∧ E19Sat.Legal R x ∧ SizeDominates R x ∧ TiedPass R x

/-- Direct bridge from executable scan bits to the exact-child signature predicate used
by `SIExactKey.si_exactchild_reach`.  No parent-validity invariant is needed for this
direction: legality and the two maximality comparisons are already scan-local. -/
theorem sigGood_sikey_of_scanInsertionOK {R : Fam} {x : Finset (Fin 13)}
    (h : SIScanInsertionOK R x) :
    SigGood E19SIExactKey.sikey R x := by
  rcases h with ⟨hxnot,hlegal,hsz,htie⟩
  have hmax : MaximalSI (insert x R) x :=
    (pass_iff_maximalSI_insert R x hxnot).mp ⟨hsz,htie⟩
  refine ⟨hlegal, ?_⟩
  have hbridge :
      MaximalSI (insert x R) x ↔
        x ∈ insert x R ∧ SigMax E19SIExactKey.sikey (insert x R) x := by
    exact E19SIMaximalEquivalence.maximalSI_iff_sigmax_sikey (insert x R) x
  exact (hbridge.mp hmax).2

#print axioms sigGood_sikey_of_scanInsertionOK

end E19SIScanToSigGood
