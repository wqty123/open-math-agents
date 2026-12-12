import SizeInterScanSemantics
import E19m.SIScanInsertionBridge
import E19BiglineBridge

namespace ScanInsertionAdapter

open Finset
open BiglineFamilyBasic SizeInterScanSemantics SizeInterMaximality
open E19Sat E19SIScanInsertionBridge

theorem costF_eq_familyCost_of_sizeRange (R : Finset (Finset (Fin 13)))
    (hsize : ∀ u ∈ R, 3 ≤ u.card ∧ u.card ≤ 5) :
    E19Sat.costF R = BiglineFamilyBasic.familyCost R := by
  unfold E19Sat.costF BiglineFamilyBasic.familyCost
  apply Finset.sum_congr rfl
  intro u hu
  exact (E19BiglineBridge.lineCost_eq_costof_of_size_range u (hsize u hu).1 (hsize u hu).2).symm

theorem scanInsertionOK_of_SIScanInsertionOK
    {R : Finset (Finset (Fin 13))} {x : Finset (Fin 13)}
    (hsize : ∀ u ∈ R, 3 ≤ u.card ∧ u.card ≤ 5)
    (h : E19SIScanInsertionBridge.SIScanInsertionOK R x) :
    SizeInterScanSemantics.ScanInsertionOK R x := by
  rcases h with ⟨hxnot, hlegal, hsizedom, htied⟩
  rcases hlegal with ⟨h3, h5, hpair, hcost⟩
  refine ⟨hxnot, ⟨h3, h5⟩, hpair, ?_, hsizedom, htied⟩
  rw [E19BiglineBridge.lineCost_eq_costof_of_size_range x h3 h5,
    ← costF_eq_familyCost_of_sizeRange R hsize]
  omega

theorem SIScanInsertionOK_of_scanInsertionOK
    {R : Finset (Finset (Fin 13))} {x : Finset (Fin 13)}
    (hsize : ∀ u ∈ R, 3 ≤ u.card ∧ u.card ≤ 5)
    (h : SizeInterScanSemantics.ScanInsertionOK R x) :
    E19SIScanInsertionBridge.SIScanInsertionOK R x := by
  refine ⟨h.notMem, ?_, h.sizeMax, h.tiedPass⟩
  refine ⟨h.sizeOk.1, h.sizeOk.2, h.pairLegal, ?_⟩
  have hc := h.costOk
  rw [← E19BiglineBridge.lineCost_eq_costof_of_size_range x h.sizeOk.1 h.sizeOk.2,
    costF_eq_familyCost_of_sizeRange R hsize]
  omega

#print axioms scanInsertionOK_of_SIScanInsertionOK
#print axioms SIScanInsertionOK_of_scanInsertionOK

end ScanInsertionAdapter
