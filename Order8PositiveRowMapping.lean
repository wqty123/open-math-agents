import Order8IncidenceReindexing
import Order8PositiveScanArithmetic

/-!
# Row-index mapping for positive exact-cover scan reflection

The positive scan tracks incidence by explicit eight-component vectors.  This file identifies
the final vector obtained from the row-indexed geometric cover with the semantic incidence
profile used by geometric cost/support arithmetic.
-/

namespace Order8BitDFS
namespace PositiveScan

open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open ExactCoverTreeReflection

/-- Total explicit incidence vector of a finite set of kernel rows. -/
def rowIncidenceVector (T : Finset (Fin 79)) : List Nat :=
  (List.range 8).map fun v => ∑ r ∈ T, (candIncVec r.val).getD v 0

theorem rowIncidenceVector_length (T : Finset (Fin 79)) :
    (rowIncidenceVector T).length = 8 := by
  simp [rowIncidenceVector]

/-- The row-incidence vector of a geometric point-clique cover is exactly its semantic
incidence list. -/
theorem rowIncidenceVector_rowIndexed_eq_incidenceList
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    rowIncidenceVector (rowIndexedFamily F) = incidenceList F := by
  apply List.ext_getElem?
  intro n
  have hlen1 : (rowIncidenceVector (rowIndexedFamily F)).length = 8 :=
    rowIncidenceVector_length _
  have hlen2 : (incidenceList F).length = 8 := incidenceList_length F
  by_cases hn : n < 8
  · let v : Fin 8 := ⟨n,hn⟩
    have hsum := rowIndexed_incidence_digit_sum_eq_incidenceAt F hclique hsize v
    have hnib :
        (∑ r ∈ rowIndexedFamily F, (candIncVec r.val).getD n 0) = incidenceAt F v := by
      calc
        (∑ r ∈ rowIndexedFamily F, (candIncVec r.val).getD n 0)
            = ∑ r ∈ rowIndexedFamily F, nib (candIncAdd.getD r.val 0) n := by
              apply Finset.sum_congr rfl
              intro r hr
              simp [candIncVec, hn]
        _ = ∑ r ∈ rowIndexedFamily F, anib (candIncAdd.getD r.val 0) v.val := by
              apply Finset.sum_congr rfl
              intro r hr
              exact bitwise_nib_eq_anib (candIncAdd.getD r.val 0) n
        _ = incidenceAt F v := hsum
    simp [rowIncidenceVector, incidenceList, hn]
    change (∑ x ∈ rowIndexedFamily F, (candIncVec x.val).getD n 0) = incidenceAt F v
    exact hnib
  · have hn8 : 8 ≤ n := Nat.le_of_not_lt hn
    have h1 : (rowIncidenceVector (rowIndexedFamily F))[n]? = none :=
      List.getElem?_eq_none (by rw [hlen1]; exact hn8)
    have h2 : (incidenceList F)[n]? = none :=
      List.getElem?_eq_none (by rw [hlen2]; exact hn8)
    rw [h1,h2]

#print axioms rowIncidenceVector_rowIndexed_eq_incidenceList

/-- Reindexing a geometric cover to kernel rows preserves cardinality. -/
theorem rowIndexedFamily_card
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    (rowIndexedFamily F).card = F.card := by
  rw [rowIndexedFamily]
  exact Finset.card_image_of_injOn (rowOfCliqueTotal_injOn_valid F hclique hsize)

#print axioms rowIndexedFamily_card

end PositiveScan
end Order8BitDFS
