import E19m.CliqueCoreExactSupportTransport
import E19m.E2ETarget
import E19m.LinearCoverCostBridge

/-!
Adapter from the representative-transport endpoint to the anchored-enumeration
certificate interface.  It does not assume any certificate beyond the abstract
per-core exact-support interface supplied as `cert`.
-/

namespace E19CliqueCoreRepresentatives

open Finset E19IncidencePBD E19PBD6Data E19PBD6Sat E19PBD6Census E19PBD6ExactCensus
open E19PaddingClassify E19CoreExactSupport E19CliqueExtraction E19Sat E19SatTarget
open E19E2ETarget E19LinearCoverCostBridge

/-- Original anchored-core mask list.  The canonical-coordinate representative uses the
same six masks in a coordinate rearrangement, hence the same unordered state. -/
def coreMaskList (ci : Fin 15) : List ℕ :=
  List.ofFn fun i : Fin 6 => coreMask ci.1 i.1

theorem canonicalCore_family_eq_stateOf (ci : Fin 15) :
    (Finset.univ.image (canonicalCoreBlocks ci)) = stateOf (coreMaskList ci) [] [] := by
  fin_cases ci <;> decide

theorem exists_img_coreState_subset_of_transport
    (inp : Fin 6 → Finset (Fin 13)) (S : Finset (Finset (Fin 13)))
    (ci : Fin 15) (ρ : Fin 6 ≃ Fin 6) (σ : Fin 13 ≃ Fin 13)
    (htr : ∀ i : Fin 6, ((canonicalCoreBlocks ci) (ρ i)).map σ.toEmbedding = inp i)
    (hsub : ∀ i : Fin 6, inp i ∈ S) :
    ∃ τ : Fin 13 ≃ Fin 13, E19Sat.img τ (stateOf (coreMaskList ci) [] []) ⊆ S := by
  refine ⟨σ, ?_⟩
  intro X hX
  rw [← canonicalCore_family_eq_stateOf ci] at hX
  simp [E19Sat.img] at hX
  obtain ⟨k, hk⟩ := hX
  subst X
  obtain ⟨i, rfl⟩ := ρ.surjective k
  rw [htr i]
  exact hsub i

theorem costF_large_filter_eq_choose_sum (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), a.card ≤ 5) :
    costF (L.filter (fun b => 3 ≤ b.card)) =
      ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) := by
  unfold costF
  refine Finset.sum_congr rfl ?_
  intro a ha
  have h3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
  exact costof_eq_choose_two_sub_one h3 (hle5 a ha)

/-- Generic composition with anchored exact-support certificates.  The remaining
certificate obligation is precisely one anchored enumeration theorem per core index
and exact target `T`; no padding/census/permutation reasoning remains in the caller. -/
theorem clique_core_colorable_of_exact_support_and_anchor_certs
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcovercost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card),
      (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (hsize2 : ∀ A ∈ L, 2 ≤ A.card)
    (hlinear : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (cert : ∀ ci : Fin 15, ∀ H : Finset (Finset (Fin 13)),
      (∀ A ∈ H, 2 ≤ A.card) →
      (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5) →
      costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23 →
      ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card = T →
      (∃ σ : Fin 13 ≃ Fin 13,
        E19Sat.img σ (stateOf (coreMaskList ci) [] []) ⊆ H.filter (fun A => 3 ≤ A.card)) →
      ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨ni, ci, e, ρ, σ, hcensus, hexact, htr⟩ :=
    clique_core_transport_of_exact_support L C T hC hsub hsize hcovercost hsupport hT12 hlinC hpairC
  have hinputsub : ∀ i : Fin 6, enumSix C hC i ∈ L.filter (fun b => 3 ≤ b.card) := by
    intro i
    exact hsub (enumSix_mem C hC i)
  have hcore := exists_img_coreState_subset_of_transport (enumSix C hC)
    (L.filter (fun b => 3 ≤ b.card)) ci ρ σ htr hinputsub
  have hcostF : costF (L.filter (fun A => 3 ≤ A.card)) ≤ 23 := by
    rw [costF_large_filter_eq_choose_sum L (fun a ha => (hsize a ha).2)]
    exact hcovercost
  exact cert ci L hsize2 hlinear (fun a ha => (hsize a ha).2) hcostF hsupport hcore

#print axioms canonicalCore_family_eq_stateOf
#print axioms exists_img_coreState_subset_of_transport
#print axioms clique_core_colorable_of_exact_support_and_anchor_certs

end E19CliqueCoreRepresentatives
