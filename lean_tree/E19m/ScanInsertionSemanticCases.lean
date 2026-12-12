import E19m.SIScanInsertionBridge
import E19m.ScanToMaximalBridge
import E19m.TiedPassVacuity

open SizeInterMaximality

namespace E19ScanInsertionSemanticCases

/-- Equal-size arithmetic scan case, expressed directly as the executable insertion predicate.
Legality already implies freshness through the candidate size/intersection contradiction. -/
theorem scanInsertionOK_of_scanTieFormula
    {R : Finset (Finset (Fin 13))} {x : Finset (Fin 13)} {msz mb : ℕ}
    (hlegal : E19Sat.Legal R x)
    (hsizebound : ∀ m ∈ R, m.card ≤ msz)
    (hge : msz ≤ x.card)
    (hmaxbase : ∀ m ∈ R, m.card = x.card → interCount R m ≤ mb)
    (hargmax : ∃ m ∈ R, m.card = x.card ∧ interCount R m = mb)
    (hscan : ScanTieFormula R x mb (interCount R x)) :
    E19SIScanInsertionBridge.SIScanInsertionOK R x := by
  have hxnot : x ∉ R := E19SIScanInsertionBridge.not_mem_of_legal hlegal
  have hdom := sizeDominates_of_maxsize_le R x msz hsizebound hge
  have htie := (scanTieFormula_iff_tiedPass R x mb hmaxbase hargmax).mp hscan
  exact ⟨hxnot,hlegal,hdom,htie⟩

/-- Larger-than-maximum case, including root.  No argmax evidence is needed because the
tied intersection test is vacuous. -/
theorem scanInsertionOK_of_gt_maxsize
    {R : Finset (Finset (Fin 13))} {x : Finset (Fin 13)} {msz : ℕ}
    (hlegal : E19Sat.Legal R x)
    (hsizebound : ∀ m ∈ R, m.card ≤ msz)
    (hgt : msz < x.card) :
    E19SIScanInsertionBridge.SIScanInsertionOK R x := by
  have hxnot : x ∉ R := E19SIScanInsertionBridge.not_mem_of_legal hlegal
  have hpass := scanPass_of_gt_maxsize R x msz hsizebound hgt
  exact ⟨hxnot,hlegal,hpass.1,hpass.2⟩

#print axioms scanInsertionOK_of_scanTieFormula
#print axioms scanInsertionOK_of_gt_maxsize

end E19ScanInsertionSemanticCases
