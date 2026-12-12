import E19m.TargetViability
import E19m.CliqueCoreAnchorAdapter
import E19m.TerminalColoringBridge

/-!
Arithmetic impossibility proofs for anchored exact-support cases with no certificates.
-/

open Finset E19Sat E19TargetViability E19TerminalColoringBridge E19CliqueCoreRepresentatives

namespace E19AnchorVacuity

theorem costF_image_perm (W : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    costF (img e W) = costF W := by
  unfold costF img
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.card_map]
  · intro a ha b hb hab
    exact Finset.map_injective e.toEmbedding hab

theorem support_card_image_perm (W : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    ((img e W).biUnion id).card = (W.biUnion id).card := by
  rw [img, support_image_perm_eq_map, Finset.card_map]

theorem impossible_of_core_bounds
    (Hlarge : Finset (Finset (Fin 13))) (T s0 c0 : ℕ)
    (core : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13)
    (hsize : ∀ A ∈ Hlarge, 3 ≤ A.card ∧ A.card ≤ 5)
    (hcost : costF Hlarge ≤ 23)
    (hsupp : (Hlarge.biUnion id).card = T)
    (hcoresub : img σ core ⊆ Hlarge)
    (hs0 : (core.biUnion id).card = s0)
    (hc0 : costF core = c0)
    (hmax : s0 + 3 * ((23 - c0) / 2) < T) : False := by
  have hbound := completion_support_bound hcoresub hsize hcost
  have hsupK : ((img σ core).biUnion id).card = s0 := by
    rw [support_card_image_perm, hs0]
  have hcostK : costF (img σ core) = c0 := by
    rw [costF_image_perm, hc0]
  rw [hsupp, hsupK, hcostK] at hbound
  omega

theorem impossible_of_core_support_gt
    (Hlarge : Finset (Finset (Fin 13))) (T s0 : ℕ)
    (core : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13)
    (hsupp : (Hlarge.biUnion id).card = T)
    (hcoresub : img σ core ⊆ Hlarge)
    (hs0 : (core.biUnion id).card = s0)
    (hlt : T < s0) : False := by
  have hsubsupport : (img σ core).biUnion id ⊆ Hlarge.biUnion id := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
    exact Finset.mem_biUnion.mpr ⟨A, hcoresub hA, hxA⟩
  have hle := Finset.card_le_card hsubsupport
  have hsupK : ((img σ core).biUnion id).card = s0 := by
    rw [support_card_image_perm, hs0]
  rw [hsupp, hsupK] at hle
  omega

theorem core3_support_card :
    ((stateOf (coreMaskList ⟨3, by decide⟩) [] []).biUnion id).card = 9 := by
  decide

theorem core3_cost : costF (stateOf (coreMaskList ⟨3, by decide⟩) [] []) = 21 := by
  decide

theorem core10_support_card :
    ((stateOf (coreMaskList ⟨10, by decide⟩) [] []).biUnion id).card = 12 := by
  decide

theorem core10_cost : costF (stateOf (coreMaskList ⟨10, by decide⟩) [] []) = 22 := by
  decide

theorem core13_support_card :
    ((stateOf (coreMaskList ⟨13, by decide⟩) [] []).biUnion id).card = 13 := by
  decide

theorem vacuous_c13_t12
    (H : Finset (Finset (Fin 13)))
    (_hsize2 : ∀ A ∈ H, 2 ≤ A.card)
    (_hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (_hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (_hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card = 12)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13,
      img σ (stateOf (coreMaskList ⟨13, by decide⟩) [] []) ⊆
        H.filter (fun A => 3 ≤ A.card)) :
    CoverProperColoring H := by
  exfalso
  obtain ⟨σ, hσ⟩ := hcore
  exact impossible_of_core_support_gt _ 12 13 _ σ hsupp hσ core13_support_card (by norm_num)

theorem vacuous_c3_t13
    (H : Finset (Finset (Fin 13)))
    (_hsize2 : ∀ A ∈ H, 2 ≤ A.card)
    (_hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card = 13)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13,
      img σ (stateOf (coreMaskList ⟨3, by decide⟩) [] []) ⊆
        H.filter (fun A => 3 ≤ A.card)) :
    CoverProperColoring H := by
  exfalso
  obtain ⟨σ, hσ⟩ := hcore
  have hsize35 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), 3 ≤ A.card ∧ A.card ≤ 5 := by
    intro A hA
    exact ⟨(Finset.mem_filter.mp hA).2, hle5 A hA⟩
  exact impossible_of_core_bounds _ 13 9 21 _ σ hsize35 hcost hsupp hσ
    core3_support_card core3_cost (by norm_num)

theorem vacuous_c10_t13
    (H : Finset (Finset (Fin 13)))
    (_hsize2 : ∀ A ∈ H, 2 ≤ A.card)
    (_hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card = 13)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13,
      img σ (stateOf (coreMaskList ⟨10, by decide⟩) [] []) ⊆
        H.filter (fun A => 3 ≤ A.card)) :
    CoverProperColoring H := by
  exfalso
  obtain ⟨σ, hσ⟩ := hcore
  have hsize35 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), 3 ≤ A.card ∧ A.card ≤ 5 := by
    intro A hA
    exact ⟨(Finset.mem_filter.mp hA).2, hle5 A hA⟩
  exact impossible_of_core_bounds _ 13 12 22 _ σ hsize35 hcost hsupp hσ
    core10_support_card core10_cost (by norm_num)

#print axioms impossible_of_core_bounds
#print axioms vacuous_c13_t12
#print axioms vacuous_c3_t13
#print axioms vacuous_c10_t13

end E19AnchorVacuity
