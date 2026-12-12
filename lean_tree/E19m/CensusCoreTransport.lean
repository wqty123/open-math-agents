import E19m.PBD6IncidenceBridge
import E19m.PBD6PaddingAlignment
import E19m.CoreRepresentativeTransport
import E19m.CoreExactSupport

/-!
End-to-end census-to-representative transport interface for high-clique six-block cores.

The PBD6 census classifies incidence types only up to a coordinate permutation.  This module
first reindexes the input blocks by that permutation, then reruns the padding-orbit interface in
the resulting exact canonical-design coordinates, and finally invokes primal vertex transport to
one of the fifteen anchored representative cores.
-/

namespace E19CensusCoreTransport

open E19CliqueCoreRepresentatives
open E19PBD6Data E19PBD6Sat E19PBD6Census
open E19CliqueExtraction

/-- Kernel bit decoding agrees with the padding classifier's six-bit finset decoding. -/
theorem decode6_eq_paddingMask (m : ℕ) :
    E19AtomicMask.decode 6 m = E19PaddingClassify.maskToFinset m := by
  ext i
  simp [E19AtomicMask.decode, E19PaddingClassify.maskToFinset,
    E19DesignAutomorphismTransport.bit_eq_testBit]

/-- Convert a census row state to the padding classifier's list-to-finset design format. -/
theorem stateOf_eq_paddingMask_toFinset (bs : List ℕ) :
    stateOf bs = ((bs.map E19PaddingClassify.maskToFinset).toFinset) := by
  ext q
  constructor
  · intro hq
    rw [stateOf, Finset.mem_image] at hq
    obtain ⟨m, hm, rfl⟩ := hq
    rw [List.mem_toFinset] at hm
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨m, hm, (decode6_eq_paddingMask m).symm⟩
  · intro hq
    rw [List.mem_toFinset, List.mem_map] at hq
    obtain ⟨m, hm, rfl⟩ := hq
    rw [stateOf, Finset.mem_image]
    refine ⟨m, ?_, ?_⟩
    · exact List.mem_toFinset.mpr hm
    · exact decode6_eq_paddingMask m

/-- The padding-alignment row table is literally the classifier design table in types `<10`. -/
theorem paddingDesignMasks_eq_designOf (ty : ℕ) (hty : ty < 10) :
    E19PBD6PaddingAlignment.paddingDesignMasks ty = E19PaddingClassify.designOf ty := by
  interval_cases ty <;> rfl

/-- Inverse index for membership in the ten exact census rows. -/
theorem exists_ty_of_exactIndices_mem {x : ℕ} (hx : x ∈ exactIndices) :
    ∃ ty : ℕ, ty < 10 ∧ exactIndices.getD ty 0 = x := by
  simp [exactIndices] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩
  · exact ⟨3, by omega, rfl⟩
  · exact ⟨4, by omega, rfl⟩
  · exact ⟨5, by omega, rfl⟩
  · exact ⟨6, by omega, rfl⟩
  · exact ⟨7, by omega, rfl⟩
  · exact ⟨8, by omega, rfl⟩
  · exact ⟨9, by omega, rfl⟩

/-- Every exact census state is one of the ten padding-classifier canonical designs. -/
theorem exact_state_eq_padding_designFinset
    (i : Fin nodes.length) (hi : i.val ∈ exactIndices) :
    ∃ ty : ℕ, ty < 10 ∧ states i = E19PaddingClassify.designFinset ty := by
  obtain ⟨ty, hty, hpos⟩ := exists_ty_of_exactIndices_mem hi
  refine ⟨ty, hty, ?_⟩
  have hrow := E19PBD6PaddingAlignment.exact_row_eq_padding_design ty hty
  rw [hpos] at hrow
  calc
    states i = stateOf (nodes.getD i.val []) := rfl
    _ = (((nodes.getD i.val []).map E19PaddingClassify.maskToFinset).toFinset) :=
      stateOf_eq_paddingMask_toFinset (nodes.getD i.val [])
    _ = ((E19PBD6PaddingAlignment.paddingDesignMasks ty).map
          E19PaddingClassify.maskToFinset).toFinset := by rw [hrow]
    _ = ((E19PaddingClassify.designOf ty).map
          E19PaddingClassify.maskToFinset).toFinset := by
      rw [paddingDesignMasks_eq_designOf ty hty]
    _ = E19PaddingClassify.designFinset ty := rfl

/-- Reindex the six input blocks by the census coordinate permutation so that their incidence
types are exactly the padding classifier's canonical `designFinset`. -/
theorem census_reindexed_incTypes_exact_design
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).Nonempty) :
    ∃ ty : ℕ, ty < 10 ∧ ∃ e : Fin 6 ≃ Fin 6,
      E19IncidencePBD.incTypes (fun j => A (e.symm j)) =
        E19PaddingClassify.designFinset ty := by
  obtain ⟨i, e, hstate, hiexact⟩ := E19PBD6IncidenceBridge.incidence_types_census A hlin hpair
  obtain ⟨ty, hty, hdesign⟩ := exact_state_eq_padding_designFinset i hiexact
  refine ⟨ty, hty, e, ?_⟩
  calc
    E19IncidencePBD.incTypes (fun j => A (e.symm j)) =
        E19PBD6Sat.img e (E19IncidencePBD.incTypes A) :=
      E19IncidencePBD.incTypes_reindex A e
    _ = states i := hstate.symm
    _ = E19PaddingClassify.designFinset ty := hdesign

/-- Support is invariant under reindexing the six block coordinates. -/
theorem support6_reindex (A : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) :
    E19IncidencePBD.support6 (fun j => A (e.symm j)) = E19IncidencePBD.support6 A := by
  ext z
  simp [E19IncidencePBD.support6]
  constructor
  · rintro ⟨i, hz⟩
    exact ⟨e.symm i, hz⟩
  · rintro ⟨i, hz⟩
    exact ⟨e i, by simpa using hz⟩

/-- Total geometric cost is invariant under reindexing the six block coordinates. -/
theorem sum_cost_reindex (A : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) :
    (∑ i : Fin 6, (((A (e.symm i)).card).choose 2 - 1)) =
      ∑ i : Fin 6, (((A i).card).choose 2 - 1) := by
  exact Equiv.sum_comp e.symm (fun i => ((A i).card.choose 2 - 1))

/-- Generalized padding-orbit witness for an already indexed six-block core.  This is the
`enumSix`-free form of `exists_enumSix_padding_witness`; all geometric arithmetic inputs are
already expressed in the indexed coordinates. -/
theorem exists_padding_witness_of_indexed_core
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ)
    (hlinA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).card ≤ 1)
    (hty : ty < 10)
    (hinc : E19IncidencePBD.incTypes A = E19PaddingClassify.designFinset ty)
    (hsizeA : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5)
    (hcostA : ∑ i : Fin 6, ((A i).card.choose 2 - 1) ≤ 23)
    (hsupA : (E19IncidencePBD.support6 A).card ≤ 13)
    (hreach : 12 ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2)) :
    ∃ perm rep : List ℕ,
      List.Perm perm canonical6 ∧
      List.Perm ((E19PaddingClassify.designOf ty).map
        (E19PaddingClassify.imageMask perm)) (E19PaddingClassify.designOf ty) ∧
      E19PaddingClassify.actPad (privateCountList A) perm = rep ∧
      rep ∈ E19PaddingClassify.repsOf ty := by
  have hviable : E19PaddingClassify.viable (E19PaddingClassify.designOf ty)
      (E19CorePaddingBridge.degList ty) (E19CorePaddingBridge.privatePad A) = true :=
    E19CorePaddingBridge.viable_privatePad_true A ty hlinA hty hinc hsizeA hcostA hsupA hreach
  have hbounds := E19CorePaddingBridge.privatePad_bounds_semantic A ty hlinA hty hinc hsizeA
  have hlen : (E19CorePaddingBridge.privatePad A).length = 6 := by
    simp [E19CorePaddingBridge.privatePad]
  obtain ⟨perm, rep, hperm0, hauto, hact, hmem⟩ :=
    E19PaddingClassify.exists_padding_witness_semantic ty
      (E19CorePaddingBridge.privatePad A) hty hlen hbounds hviable
  have hperm : List.Perm perm canonical6 := hperm0
  have hpad : E19CorePaddingBridge.privatePad A = privateCountList A := rfl
  rw [hpad] at hact
  exact ⟨perm, rep, hperm, hauto, hact, hmem⟩

/-- Full high-clique chain: extract a census coordinate permutation, reindex to exact canonical
incidence coordinates, run the padding classifier, and transport to an anchored representative
core by a global vertex permutation. -/
theorem exists_representative_transport_of_census_core
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ ty : ℕ, ty < 10 ∧ ∃ eC : Fin 6 ≃ Fin 6, ∃ perm : List ℕ,
      ∃ hperm : List.Perm perm canonical6,
      List.Perm ((E19PaddingClassify.designOf ty).map
        (E19PaddingClassify.imageMask perm)) (E19PaddingClassify.designOf ty) ∧
      ∃ ci : Fin 15, ∃ σ : Fin 13 ≃ Fin 13, ∀ j : Fin 6,
        (coreCanonicalBlocks ci j).map σ.toEmbedding =
          enumSix C hC (eC.symm ((equivOfNatPerm perm hperm).symm j)) := by
  let A := enumSix C hC
  have hlinA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).card ≤ 1 := by
    dsimp [A]
    exact enumSix_linear C hC hlinC
  have hpairA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).Nonempty := by
    dsimp [A]
    exact enumSix_pairwise_nonempty C hC hpairC
  obtain ⟨ty, hty, eC, hincB0⟩ := census_reindexed_incTypes_exact_design A hlinA hpairA
  let B : Fin 6 → Finset (Fin 13) := fun j => A (eC.symm j)
  have hincB : E19IncidencePBD.incTypes B = E19PaddingClassify.designFinset ty := hincB0
  have hlinB : ∀ i j : Fin 6, i ≠ j → ((B i) ∩ (B j)).card ≤ 1 := by
    intro i j hij
    change ((A (eC.symm i)) ∩ (A (eC.symm j))).card ≤ 1
    apply hlinA
    intro hs
    apply hij
    exact eC.symm.injective hs
  have hsizeA : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5 := by
    intro i
    have hmem : A i ∈ L.filter (fun b => 3 ≤ b.card) := by
      dsimp [A]
      exact hsub (enumSix_mem C hC i)
    exact hsize (A i) hmem
  have hsizeB : ∀ i : Fin 6, 3 ≤ (B i).card ∧ (B i).card ≤ 5 := by
    intro i
    exact hsizeA (eC.symm i)
  have hcostA : ∑ i : Fin 6, ((A i).card.choose 2 - 1) ≤ 23 := by
    have hsum : ∑ i : Fin 6, ((A i).card.choose 2 - 1) =
        ∑ a ∈ C, (a.card.choose 2 - 1) := by
      dsimp [A]
      exact sum_enumSix_eq_sum C hC fun a => a.card.choose 2 - 1
    rw [hsum]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
      hcost
  have hcostB : ∑ i : Fin 6, ((B i).card.choose 2 - 1) ≤ 23 := by
    change (∑ i : Fin 6, (((A (eC.symm i)).card).choose 2 - 1)) ≤ 23
    rw [sum_cost_reindex A eC]
    exact hcostA
  have hsupA : (E19IncidencePBD.support6 A).card ≤ 13 := Finset.card_le_univ _
  have hsupB : (E19IncidencePBD.support6 B).card ≤ 13 := Finset.card_le_univ _
  have hreachT := E19CoreExactSupport.enumSix_support_reaches_target
    L C T hC hsub hsize hcost hsupport
  have hreachA : 12 ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2) := by
    have hreach2 : T ≤ (E19IncidencePBD.support6 A).card +
        3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2) := by
      change T ≤ (((Finset.univ : Finset (Fin 6)).biUnion fun i => enumSix C hC i).card) +
        3 * ((23 - ∑ i : Fin 6, ((enumSix C hC i).card.choose 2 - 1)) / 2)
      exact hreachT
    omega
  have hreachB : 12 ≤ (E19IncidencePBD.support6 B).card +
      3 * ((23 - ∑ i : Fin 6, ((B i).card.choose 2 - 1)) / 2) := by
    have hs := support6_reindex A eC
    have hc := sum_cost_reindex A eC
    change 12 ≤ (E19IncidencePBD.support6 (fun j => A (eC.symm j))).card +
      3 * ((23 - ∑ i : Fin 6, (((A (eC.symm i)).card).choose 2 - 1)) / 2)
    rw [hs, hc]
    exact hreachA
  obtain ⟨perm, rep, hperm, hauto, hact, hmem⟩ :=
    exists_padding_witness_of_indexed_core B ty hlinB hty hincB hsizeB hcostB hsupB hreachB
  have hincB_child : incTypes B = E19PaddingClassify.designFinset ty := hincB
  have hlinB_child : ∀ i j : Fin 6, i ≠ j → ((B i) ∩ (B j)).card ≤ 1 := hlinB
  obtain ⟨ci, σ, hσ⟩ :=
    E19CoreRepresentativeTransport.exists_core_representative_transport_of_padding_witness
      B ty perm rep hlinB_child hincB_child hperm hauto hact hmem
  refine ⟨ty, hty, eC, perm, hperm, hauto, ci, σ, ?_⟩
  intro j
  calc
    (coreCanonicalBlocks ci j).map σ.toEmbedding =
        B ((equivOfNatPerm perm hperm).symm j) := hσ j
    _ = enumSix C hC (eC.symm ((equivOfNatPerm perm hperm).symm j)) := rfl

#print axioms census_reindexed_incTypes_exact_design
#print axioms exists_padding_witness_of_indexed_core
#print axioms exists_representative_transport_of_census_core

end E19CensusCoreTransport
