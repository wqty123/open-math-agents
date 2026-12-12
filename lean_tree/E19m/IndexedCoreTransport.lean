import E19m.CoreRepresentativeTransport
import E19m.CorePaddingBridge

/-!
Coordinate-system-free indexed-core transport interface.

Unlike `HighcliqueCoreTransport`, this theorem does not mention `enumSix` or the ambient cover.
It is the form needed after the PBD census reindexes an arbitrary input core by a coordinate
equivalence: cost/support reachability can be transported independently and then this theorem
applies directly.
-/

namespace E19IndexedCoreTransport

open E19CliqueCoreRepresentatives
open E19CoreRepresentativeTransport


theorem indexed_core_cost_reindex
    (A : Fin 6 → Finset (Fin 13)) (e0 : Fin 6 ≃ Fin 6) :
    (∑ i : Fin 6, (((fun j => A (e0.symm j)) i).card.choose 2 - 1)) =
      ∑ i : Fin 6, ((A i).card.choose 2 - 1) := by
  exact Fintype.sum_equiv e0.symm
    (fun i => ((A (e0.symm i)).card.choose 2 - 1))
    (fun i => ((A i).card.choose 2 - 1))
    (fun x => rfl)

theorem indexed_core_support_reindex
    (A : Fin 6 → Finset (Fin 13)) (e0 : Fin 6 ≃ Fin 6) :
    E19IncidencePBD.support6 (fun j => A (e0.symm j)) =
      E19IncidencePBD.support6 A := by
  exact E19IncidencePBD.support6_reindex A e0

theorem indexed_core_data_reindex
    (A : Fin 6 → Finset (Fin 13)) (e0 : Fin 6 ≃ Fin 6)
    (hcostA : ∑ i : Fin 6, ((A i).card.choose 2 - 1) ≤ 23)
    (hsupA : (E19IncidencePBD.support6 A).card ≤ 13)
    (hreachA : 12 ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2)) :
    (∑ i : Fin 6, (((fun j => A (e0.symm j)) i).card.choose 2 - 1) ≤ 23) ∧
    ((E19IncidencePBD.support6 (fun j => A (e0.symm j))).card ≤ 13) ∧
    (12 ≤ (E19IncidencePBD.support6 (fun j => A (e0.symm j))).card +
      3 * ((23 - ∑ i : Fin 6, (((fun j => A (e0.symm j)) i).card.choose 2 - 1)) / 2)) := by
  rw [indexed_core_cost_reindex A e0, indexed_core_support_reindex A e0]
  exact ⟨hcostA, hsupA, hreachA⟩

theorem exists_indexed_core_representative_transport
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ)
    (hlinA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).card ≤ 1)
    (hsizeA : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5)
    (hcostA : ∑ i : Fin 6, ((A i).card.choose 2 - 1) ≤ 23)
    (hsupA : (E19IncidencePBD.support6 A).card ≤ 13)
    (hreachA : 12 ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2))
    (hty : ty < 10)
    (hinc : E19IncidencePBD.incTypes A = E19PaddingClassify.designFinset ty) :
    ∃ ci : Fin 15, ∃ e : Fin 6 ≃ Fin 6, ∃ σ : Fin 13 ≃ Fin 13,
      ∀ j : Fin 6,
        (coreCanonicalBlocks ci j).map σ.toEmbedding =
          A (e.symm j) := by
  have hviable : E19PaddingClassify.viable (E19PaddingClassify.designOf ty)
      (E19CorePaddingBridge.degList ty)
      (E19CorePaddingBridge.privatePad A) = true :=
    E19CorePaddingBridge.viable_privatePad_true A ty hlinA hty hinc hsizeA hcostA hsupA hreachA
  have hbounds := E19CorePaddingBridge.privatePad_bounds_semantic A ty hlinA hty hinc hsizeA
  have hlen : (E19CorePaddingBridge.privatePad A).length = 6 := by
    simp [E19CorePaddingBridge.privatePad]
  obtain ⟨perm, rep, hperm, hauto, hact, hmem⟩ :=
    E19PaddingClassify.exists_padding_witness_semantic ty
      (E19CorePaddingBridge.privatePad A) hty hlen hbounds hviable
  have hact' : E19PaddingClassify.actPad (privateCountList A) perm = rep := by
    exact hact
  obtain ⟨ci, σ, hσ⟩ :=
    exists_core_representative_transport_of_padding_witness
      A ty perm rep hlinA hinc hperm hauto hact' hmem
  exact ⟨ci, equivOfNatPerm perm hperm, σ, hσ⟩


theorem exists_core_transport_of_reindexed_census
    (A : Fin 6 → Finset (Fin 13)) (e0 : Fin 6 ≃ Fin 6) (ty : ℕ)
    (hlinA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).card ≤ 1)
    (hsizeA : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5)
    (hcostA : ∑ i : Fin 6, ((A i).card.choose 2 - 1) ≤ 23)
    (hsupA : (E19IncidencePBD.support6 A).card ≤ 13)
    (hreachA : 12 ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2))
    (hty : ty < 10)
    (hinc0 : E19IncidencePBD.incTypes (fun j => A (e0.symm j)) =
      E19PaddingClassify.designFinset ty) :
    ∃ ci : Fin 15, ∃ etot : Fin 6 ≃ Fin 6, ∃ σ : Fin 13 ≃ Fin 13,
      ∀ j : Fin 6,
        (coreCanonicalBlocks ci j).map σ.toEmbedding =
          A (etot.symm j) := by
  let B : Fin 6 → Finset (Fin 13) := fun j => A (e0.symm j)
  have hlinB : ∀ i j : Fin 6, i ≠ j → ((B i) ∩ (B j)).card ≤ 1 := by
    intro i j hij
    change ((A (e0.symm i)) ∩ (A (e0.symm j))).card ≤ 1
    apply hlinA
    intro hs
    apply hij
    exact e0.symm.injective hs
  have hsizeB : ∀ i : Fin 6, 3 ≤ (B i).card ∧ (B i).card ≤ 5 := by
    intro i
    exact hsizeA (e0.symm i)
  have hdata := indexed_core_data_reindex A e0 hcostA hsupA hreachA
  obtain ⟨ci, e1, σ, hσ⟩ :=
    exists_indexed_core_representative_transport B ty
      hlinB hsizeB hdata.1 hdata.2.1 hdata.2.2 hty hinc0
  refine ⟨ci, e0.trans e1, σ, ?_⟩
  intro j
  have hrewrite : B (e1.symm j) = A ((e0.trans e1).symm j) := by
    rfl
  exact (hσ j).trans hrewrite

end E19IndexedCoreTransport
