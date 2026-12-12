import MinParentKeyInvarianceTest
import EnumShardMergeTest

open Finset
open SizeInterMaximality
open EnumShardMergeTest

namespace MinParentScanInterfaceTest

/-- Reverse direction used by scan reconstruction: every maximal deletion line is
exactly an insertion candidate passing the executable size/intersection test in
its deletion parent. -/
theorem maximalSI_erase_pass {H : Finset (Finset (Fin 13))} {x : Finset (Fin 13)}
    (hx : MaximalSI H x) :
    SizeDominates (H.erase x) x ∧ TiedPass (H.erase x) x := by
  have hxnot : x ∉ H.erase x := by simp
  have hins : insert x (H.erase x) = H := Finset.insert_erase hx.1
  have hm : MaximalSI (insert x (H.erase x)) x := by
    rwa [hins]
  exact (pass_iff_maximalSI_insert (H.erase x) x hxnot).mpr hm

/-- Validity of a deletion parent in the endpoint cost/linearity sense.  The scan
itself does not require the parent to satisfy the dense terminal cardinality floor. -/
theorem deletionParent_valid_of_valid {H : Finset (Finset (Fin 13))} {x : Finset (Fin 13)}
    (hx : x ∈ H) (hv : V H) : V (H.erase x) := by
  rcases hv with ⟨hsz,hlin,hcost⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact hsz a (Finset.mem_of_mem_erase ha)
  · intro a ha b hb hne
    exact hlin a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne
  · have hsum := Finset.sum_erase_add H (fun a => a.card.choose 2 - 1) hx
    omega

/-- The deleted line is a legal insertion candidate back into its deletion parent:
linearity of the original family bounds every intersection with a retained line. -/
theorem maximalDeletion_candidate_linear {H : Finset (Finset (Fin 13))} {x : Finset (Fin 13)}
    (hxmax : MaximalSI H x) (hv : V H) :
    3 ≤ x.card ∧ x.card ≤ 5 ∧
      (∀ m ∈ H.erase x, (m ∩ x).card ≤ 1) := by
  rcases hv with ⟨hsz,hlin,hcost⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (hsz x hxmax.1).1
  · exact (hsz x hxmax.1).2
  · intro m hm
    have hmH : m ∈ H := Finset.mem_of_mem_erase hm
    have hne : m ≠ x := by
      intro heq
      rw [heq] at hm
      simp at hm
    exact hlin m hmH x hxmax.1 hne

#print axioms maximalSI_erase_pass
#print axioms deletionParent_valid_of_valid
#print axioms maximalDeletion_candidate_linear

end MinParentScanInterfaceTest
