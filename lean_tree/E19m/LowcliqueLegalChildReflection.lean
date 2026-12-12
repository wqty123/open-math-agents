import E19m.LowcliqueForwardSemanticScanPerm
import E19m.LowcliqueClearCert

open Finset E19Atomic E19AtomicMask E19Sat E19E2E
open E19LowcliqueForwardSemanticScanPerm E19LowcliqueClearCert

namespace E19LowcliqueLegalChildReflection

/-- A legal addition to a well-formed row cannot already occur in that row. -/
theorem legalBits_cand_not_mem {parent : List Nat} {cand : Nat}
    (hlegal : legalBits parent cand = true) : cand ∉ parent := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hlegal
  rcases hlegal with ⟨⟨⟨⟨hb, hge⟩, hle⟩, hclear⟩, hcost⟩
  intro hmem
  have hz := hclear cand hmem
  have hself : cand &&& cand = cand := by simp
  rw [hself] at hz
  have hpop1 : popc cand ≤ 1 := (clear_eq_zero_iff_popc_le_one hb).mp hz
  omega

theorem wfBlocks_cons_of_legal {parent : List Nat} {cand : Nat}
    (hwf : wfBlocks parent = true) (hlegal : legalBits parent cand = true) :
    wfBlocks (cand :: parent) = true := by
  have hlegal0 := hlegal
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hlegal
  rcases hlegal with ⟨⟨⟨⟨hb, hge⟩, hle⟩, hclear⟩, hcost⟩
  have hnot := legalBits_cand_not_mem (parent := parent) (cand := cand) hlegal0
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf ⊢
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hxp
    · exact hb
    · exact hwf.1 x hxp
  · rw [List.nodup_cons]
    exact ⟨hnot, hwf.2⟩

theorem wfBlocks_sorted_cons_of_legal {parent : List Nat} {cand : Nat}
    (hwf : wfBlocks parent = true) (hlegal : legalBits parent cand = true) :
    wfBlocks ((cand :: parent).insertionSort (· ≤ ·)) = true :=
  wfBlocks_insertionSort_of_wf (wfBlocks_cons_of_legal hwf hlegal)

theorem costL_sorted_cons (cand : Nat) (parent : List Nat) :
    costL ((cand :: parent).insertionSort (· ≤ ·)) =
      costof (popc cand) + costL parent := by
  have hp : ((cand :: parent).insertionSort (· ≤ ·)).Perm (cand :: parent) :=
    List.perm_insertionSort (· ≤ ·) (cand :: parent)
  have hmap := hp.map (fun b => costof (popc b))
  have hsum := List.Perm.sum_eq hmap
  simpa [costL] using hsum

#print axioms wfBlocks_sorted_cons_of_legal
#print axioms costL_sorted_cons

end E19LowcliqueLegalChildReflection
