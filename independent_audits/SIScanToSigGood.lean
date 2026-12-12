import E19m.SIExactKey
import E19m.SizeInterMaximality
import E19m.SIMaximalEquivalence
import E19m.SIScanInsertionBridge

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

/-- The converse direction: the exact signature predicate already contains legality
and signature maximality, hence it is exactly the executable scan predicate. -/
theorem scanInsertionOK_of_sigGood {R : Fam} {x : Finset (Fin 13)}
    (h : SigGood E19SIExactKey.sikey R x) :
    SIScanInsertionOK R x := by
  have hxnot : x ∉ R := E19SIScanInsertionBridge.not_mem_of_legal h.1
  have hmax : MaximalSI (insert x R) x :=
    (E19SIMaximalEquivalence.maximalSI_iff_sigmax_sikey (insert x R) x).mpr
      ⟨Finset.mem_insert_self x R, h.2⟩
  obtain ⟨hsz,htie⟩ :=
    (SizeInterMaximality.pass_iff_maximalSI_insert R x hxnot).mpr hmax
  exact ⟨hxnot,h.1,hsz,htie⟩

/-- Exact equivalence between executable scan acceptance and the signature deletion
step predicate. -/
theorem scanInsertionOK_iff_sigGood {R : Fam} {x : Finset (Fin 13)} :
    SIScanInsertionOK R x ↔ SigGood E19SIExactKey.sikey R x :=
  ⟨sigGood_sikey_of_scanInsertionOK, scanInsertionOK_of_sigGood⟩

#print axioms scanInsertionOK_of_sigGood
#print axioms scanInsertionOK_iff_sigGood

end E19SIScanToSigGood
