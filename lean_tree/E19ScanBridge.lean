import E19BiglineBridge
import SizeInterScanSemantics

namespace E19ScanBridge

open BiglineFamilyBasic SizeInterMaximality SizeInterScanSemantics E19Sat E19BiglineBridge

/-- The legality part of the size/intersection scan is exactly the already-existing
`E19Sat.Legal` predicate on decoded 13-point lines. -/
theorem legal_of_scanInsertionOK {F : Finset (Finset (Fin 13))} {x : Finset (Fin 13)}
    (hv : ValidBigline F) (h : ScanInsertionOK F x) : Legal F x := by
  rcases hv with ⟨hsz, _hlin, _hcost⟩
  refine ⟨h.sizeOk.1, h.sizeOk.2, h.pairLegal, ?_⟩
  have hf := familyCost_eq_costF F hsz
  have hx := lineCost_eq_costof_of_size_range x h.sizeOk.1 h.sizeOk.2
  rw [← hf, ← hx]
  have hc := h.costOk
  omega

theorem scanCostOk_of_legal {F : Finset (Finset (Fin 13))} {x : Finset (Fin 13)}
    (hv : ValidBigline F) (h : Legal F x) :
    lineCost x + familyCost F ≤ 23 := by
  rcases hv with ⟨hsz, _hlin, _hcost⟩
  rcases h with ⟨h3, h5, _hpair, hc⟩
  have hf := familyCost_eq_costF F hsz
  have hx := lineCost_eq_costof_of_size_range x h3 h5
  rw [← hf, ← hx] at hc
  omega

/-- Exact split of `ScanInsertionOK` into existing legal-bit semantics plus the new
size/intersection maximality predicate. -/
theorem scanInsertionOK_iff_legal_and_pass
    {F : Finset (Finset (Fin 13))} {x : Finset (Fin 13)}
    (hv : ValidBigline F) (hxnot : x ∉ F) :
    ScanInsertionOK F x ↔
      Legal F x ∧ SizeDominates F x ∧ TiedPass F x := by
  constructor
  · intro h
    exact ⟨legal_of_scanInsertionOK hv h, h.sizeMax, h.tiedPass⟩
  · rintro ⟨hleg, hszmax, htie⟩
    exact ⟨hxnot, ⟨hleg.1, hleg.2.1⟩, hleg.2.2.1,
      scanCostOk_of_legal hv hleg, hszmax, htie⟩

#print axioms scanInsertionOK_iff_legal_and_pass

end E19ScanBridge
