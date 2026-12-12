import E19m.SizeInterMaximality
import E19m.MaxDeletionWeighted

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality

namespace E19SIScanInsertionBridge

abbrev Fam := Finset (Finset (Fin 13))

theorem not_mem_of_legal {W : Fam} {x : Finset (Fin 13)}
    (hlegal : E19Sat.Legal W x) : x ∉ W := by
  intro hx
  have hv := hlegal.2.2.1 x hx
  rw [Finset.inter_self] at hv
  have h3 := hlegal.1
  omega

theorem validFam_insert_of_legal {W : Fam} {x : Finset (Fin 13)}
    (hW : E19WeightedDegreeDeletion.ValidFam W) (hlegal : E19Sat.Legal W x) :
    E19WeightedDegreeDeletion.ValidFam (insert x W) := by
  obtain ⟨hsizeW,hlinW,hcostW⟩ := hW
  have hnot : x ∉ W := not_mem_of_legal hlegal
  refine ⟨?_,?_,?_⟩
  · intro u hu
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact ⟨hlegal.1,hlegal.2.1⟩
    · exact hsizeW u hu
  · intro u hu v hv hne
    rw [Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact False.elim (hne rfl)
    · exact hlegal.2.2.1 v hv
    · have h := hlegal.2.2.1 u hu
      rwa [Finset.inter_comm]
    · exact hlinW u hu v hv hne
  · unfold E19Sat.costF
    rw [Finset.sum_insert hnot]
    have hc := hlegal.2.2.2
    change costof x.card + E19Sat.costF W ≤ 23
    rw [Nat.add_comm]
    exact hc

theorem legal_of_valid_insert {W : Fam} {x : Finset (Fin 13)}
    (hxnot : x ∉ W) (hvalid : E19WeightedDegreeDeletion.ValidFam (insert x W)) :
    E19Sat.Legal W x := by
  refine ⟨?_,?_,?_, ?_⟩
  · exact (hvalid.1 x (Finset.mem_insert_self x W)).1
  · exact (hvalid.1 x (Finset.mem_insert_self x W)).2
  · intro u hu
    have hxu : x ≠ u := by
      intro hEq
      exact hxnot (hEq.symm ▸ hu)
    exact hvalid.2.1 x (Finset.mem_insert_self x W) u
      (Finset.mem_insert_of_mem hu) hxu
  · have hcost := hvalid.2.2
    unfold E19Sat.costF at hcost
    rw [Finset.sum_insert hxnot] at hcost
    change costof x.card + E19Sat.costF W ≤ 23 at hcost
    omega

/-- Exact artifact-level scan predicate for one fresh candidate insertion.

The first component is linear/cost legality.  The second and third are the raw
size-first and tied-intersection comparisons evaluated by the bitplane scan. -/
def SIScanInsertionOK (R : Fam) (x : Finset (Fin 13)) : Prop :=
  x ∉ R ∧ E19Sat.Legal R x ∧ SizeDominates R x ∧ TiedPass R x

/-- The scan predicate is exactly freshness plus validity of the inserted child plus
maximality of the inserted line.  The freshness conjunct is essential: validity and
maximality alone cannot distinguish reinserting an existing line because insertion is
set insertion. -/
theorem scanInsertionOK_iff_fresh_valid_maximal {R : Fam} {x : Finset (Fin 13)}
    (hR : E19WeightedDegreeDeletion.ValidFam R) :
    SIScanInsertionOK R x ↔
      x ∉ R ∧ E19WeightedDegreeDeletion.ValidFam (insert x R) ∧
        SizeInterMaximality.MaximalSI (insert x R) x := by
  constructor
  · rintro ⟨hxnot,hlegal,hsz,htie⟩
    refine ⟨hxnot,validFam_insert_of_legal hR hlegal,?_⟩
    exact (SizeInterMaximality.pass_iff_maximalSI_insert R x hxnot).mp ⟨hsz,htie⟩
  · rintro ⟨hxnot,hvalid,hmax⟩
    refine ⟨hxnot,legal_of_valid_insert hxnot hvalid,?_,?_⟩
    · exact ((SizeInterMaximality.pass_iff_maximalSI_insert R x hxnot).mpr hmax).1
    · exact ((SizeInterMaximality.pass_iff_maximalSI_insert R x hxnot).mpr hmax).2

#print axioms scanInsertionOK_iff_fresh_valid_maximal
#print axioms legal_of_valid_insert

end E19SIScanInsertionBridge
