import E19m.SIFinalReductionScanInsertion
import E19m.PermutationInvariance
import E19m.ReferenceEdgeTransport

namespace PrimitiveTerminalSurface

open Finset E19Atomic E19AtomicMask E19Sat
open E19InvariantSignatureDeletion

abbrev Fam := Finset (Finset (Fin 13))

/-- Primitive universal terminal-coloring surface.  It contains no scan catalog,
state key, cursor, artifact hash, or custom certificate name: only the valid-family
arithmetic and the terminal proper-coloring existence statement. -/
def HValidTargetColoring : Prop :=
  ∀ W : Finset (Finset (Fin 13)),
    (∀ u ∈ W, 3 ≤ u.card ∧ u.card ≤ 5) ∧
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card ≤ 1) ∧
      (∑ u ∈ W, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23 →
    6 ≤ W.card ∧ W.card ≤ 11 ∧ 12 ≤ (W.biUnion id).card →
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      (A ∈ W ∨ A.card = 2 ∧ ∀ U ∈ W, (A ∩ U).card ≤ 1) →
      (B ∈ W ∨ B.card = 2 ∧ ∀ U ∈ W, (B ∩ U).card ≤ 1) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

private theorem primitive_valid_iff_validFam {W : Fam} :
    ((∀ u ∈ W, 3 ≤ u.card ∧ u.card ≤ 5) ∧
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card ≤ 1) ∧
      (∑ u ∈ W, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23) ↔
    E19WeightedDegreeDeletion.ValidFam W := by
  constructor
  · intro h
    obtain ⟨hsize,hlin,hcost⟩ := h
    refine ⟨hsize,hlin,?_⟩
    simpa [E19Sat.costF, E19Sat.costof] using hcost
  · intro h
    obtain ⟨hsize,hlin,hcost⟩ := h
    refine ⟨hsize,hlin,?_⟩
    simpa [E19Sat.costF, E19Sat.costof] using hcost

private theorem terminalCertificate_of_primitive {W : Fam}
    (h : ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      (A ∈ W ∨ A.card = 2 ∧ ∀ U ∈ W, (A ∩ U).card ≤ 1) →
      (B ∈ W ∨ B.card = 2 ∧ ∀ U ∈ W, (B ∩ U).card ≤ 1) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) :
    E19TerminalColoringBridge.TerminalCertificateColoring W := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  intro A B hA hB hne hmeet
  exact hc A B hA hB hne hmeet

private theorem validFam_empty : E19WeightedDegreeDeletion.ValidFam (∅ : Fam) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    simp at hu
  · intro u hu
    simp at hu
  · simp [E19Sat.costF]

/-- The finite-dense H4 endpoint follows from one small primitive universal terminal
statement.  Scan closure is instantiated over the subtype of valid families and becomes
a logical insertion lemma: semantic completability already proves validity of the child.
No scan enumeration/catalog membership is needed in the reduction surface. -/
theorem finiteDenseH4_of_validTargetColoring
    (htermAll : HValidTargetColoring) :
    FiniteH4ExactLeafInterface.FiniteDenseH4 := by
  classical
  let Ix := { W : Fam // E19WeightedDegreeDeletion.ValidFam W }
  let states : Ix → Fam := fun i => i.1
  have hscan : ∀ i : Ix, ∀ B,
      E19SIScanInsertionBridge.SIScanInsertionOK (states i) B →
      E19SIScanStepInterface.CompletableDense (insert B (states i)) →
      ∃ j : Ix, ∃ π : Fin 13 ≃ Fin 13,
        states j = img π (insert B (states i)) := by
    intro i B _hscan hcomp
    have hvalidchild : E19WeightedDegreeDeletion.ValidFam (insert B i.1) :=
      E19SICompletableDense.validFam_of_completableDense hcomp
    refine ⟨⟨insert B i.1, hvalidchild⟩, Equiv.refl _, ?_⟩
    change insert B i.1 =
      (insert B i.1).image (Finset.map (Function.Embedding.refl (Fin 13)))
    have himg : (insert B i.1).image (Finset.map (Function.Embedding.refl (Fin 13))) =
        insert B i.1 := by
      ext X
      simp
    exact himg.symm
  have hterm : ∀ i : Ix,
      6 ≤ (states i).card ∧ (states i).card ≤ 11 ∧ 12 ≤ ((states i).biUnion id).card →
      E19TerminalColoringBridge.TerminalCertificateColoring (states i) := by
    intro i hdims
    have hpvalid : (∀ u ∈ i.1, 3 ≤ u.card ∧ u.card ≤ 5) ∧
        (∀ u ∈ i.1, ∀ v ∈ i.1, u ≠ v → (u ∩ v).card ≤ 1) ∧
        (∑ u ∈ i.1, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23 :=
      primitive_valid_iff_validFam.mpr i.2
    exact terminalCertificate_of_primitive (htermAll i.1 hpvalid hdims)
  have hroot : states ⟨∅, validFam_empty⟩ =
      img (Equiv.refl (Fin 13)) (∅ : Fam) := by
    unfold states img
    simp
  exact E19SIFinalReductionScanInsertion.finiteDenseH4_of_scanInsertionOK_completable_coverage
    states hscan hterm (i0 := ⟨∅, validFam_empty⟩) (e0 := Equiv.refl (Fin 13)) hroot


/-- Numeric row-bitset encoding used only to choose a canonical representative inside
an isomorphism orbit.  Since rows are distinct, the numeric order of this bitset is the
lexicographic order of the descending row masks. -/
def encFamily (W : Finset (Finset (Fin 13))) : ℕ :=
  W.sum fun A => 2 ^ (A.sum fun v => 2 ^ v.val)

/-- Primitive min-encoding terminal chunk.  The minimality conjunct is outside the
per-chunk coloring implication: a state is in scope only when it is itself the minimum
encoding of its whole permutation orbit and its encoding has the requested residue. -/
def HValidTargetColoringMinChunk (C r : ℕ) : Prop :=
  ∀ W : Finset (Finset (Fin 13)),
    (∀ u ∈ W, 3 ≤ u.card ∧ u.card ≤ 5) ∧
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card ≤ 1) ∧
      (∑ u ∈ W, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23 →
    6 ≤ W.card ∧ W.card ≤ 11 ∧ 12 ≤ (W.biUnion id).card →
    ((∀ π : Fin 13 ≃ Fin 13, encFamily W ≤ encFamily (img π W)) ∧ encFamily W % C = r) →
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      (A ∈ W ∨ A.card = 2 ∧ ∀ U ∈ W, (A ∩ U).card ≤ 1) →
      (B ∈ W ∨ B.card = 2 ∧ ∀ U ∈ W, (B ∩ U).card ≤ 1) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

theorem exists_min_encoding_perm (W : Fam) :
    ∃ π : Fin 13 ≃ Fin 13, ∀ σ : Fin 13 ≃ Fin 13,
      encFamily (img π W) ≤ encFamily (img σ W) := by
  classical
  let f : (Fin 13 ≃ Fin 13) → ℕ := fun π => encFamily (img π W)
  have hne : (Finset.univ : Finset (Fin 13 ≃ Fin 13)).Nonempty :=
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨π, _hπmem, hπ⟩ := Finset.exists_min_image Finset.univ f hne
  exact ⟨π, fun σ => hπ σ (Finset.mem_univ σ)⟩

theorem primitive_valid_img (π : Fin 13 ≃ Fin 13) {W : Fam}
    (hvalid : (∀ u ∈ W, 3 ≤ u.card ∧ u.card ≤ 5) ∧
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card ≤ 1) ∧
      (∑ u ∈ W, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23) :
    (∀ u ∈ img π W, 3 ≤ u.card ∧ u.card ≤ 5) ∧
      (∀ u ∈ img π W, ∀ v ∈ img π W, u ≠ v → (u ∩ v).card ≤ 1) ∧
      (∑ u ∈ img π W, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23 := by
  obtain ⟨hsize,hlin,hcost⟩ := hvalid
  refine ⟨?_, ?_, ?_⟩
  · intro A' hA'
    unfold img at hA'
    rw [Finset.mem_image] at hA'
    obtain ⟨A,hA,rfl⟩ := hA'
    rw [Finset.card_map]
    exact hsize A hA
  · exact E19PermutationInvariance.linear_imgFamily π W hlin
  · have hc := E19PermutationInvariance.sum_cost_imgFamily π W
      (fun k => if k = 3 then 2 else if k = 4 then 5 else 9)
    change (∑ u ∈ E19PermutationInvariance.imgFamily π W,
      if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23
    rw [hc]
    exact hcost

theorem primitive_dims_img (π : Fin 13 ≃ Fin 13) {W : Fam}
    (hdims : 6 ≤ W.card ∧ W.card ≤ 11 ∧ 12 ≤ (W.biUnion id).card) :
    6 ≤ (img π W).card ∧ (img π W).card ≤ 11 ∧ 12 ≤ ((img π W).biUnion id).card := by
  obtain ⟨h6,h11,hsupport⟩ := hdims
  have hcard : (img π W).card = W.card :=
    E19PermutationInvariance.card_imgFamily π W
  have hsup : ((img π W).biUnion id).card = (W.biUnion id).card :=
    E19PermutationInvariance.support_imgFamily_card π W
  rw [hcard, hsup]
  exact ⟨h6,h11,hsupport⟩

/-- Min-encoding residue chunks are complete: every orbit has a minimum-encoding
representative, and terminal coloring transports back along the permutation. -/
theorem validTargetColoring_of_minChunkwise {C : ℕ} (hC : 0 < C)
    (hchunks : ∀ r, r < C → HValidTargetColoringMinChunk C r) :
    HValidTargetColoring := by
  classical
  intro W hvalid hdims
  obtain ⟨π,hmin⟩ := exists_min_encoding_perm W
  let V : Fam := img π W
  have hVvalid := primitive_valid_img π hvalid
  have hVdims := primitive_dims_img π hdims
  have hVmin : ∀ σ : Fin 13 ≃ Fin 13, encFamily V ≤ encFamily (img σ V) := by
    intro σ
    unfold V
    rw [E19ReferenceEdgeTransport.img_comp π σ W]
    exact hmin (π.trans σ)
  have hcolV := hchunks (encFamily V % C) (Nat.mod_lt _ hC) V hVvalid hVdims ⟨hVmin,rfl⟩
  have htermV : E19TerminalColoringBridge.TerminalCertificateColoring V := hcolV
  have htermW := E19TerminalColoringBridge.terminalCertificateColoring_of_image W π
    (by simpa [V, img] using htermV)
  exact htermW

theorem finiteDenseH4_of_minChunkwise_validTargetColoring {C : ℕ} (hC : 0 < C)
    (hchunks : ∀ r, r < C → HValidTargetColoringMinChunk C r) :
    FiniteH4ExactLeafInterface.FiniteDenseH4 :=
  finiteDenseH4_of_validTargetColoring (validTargetColoring_of_minChunkwise hC hchunks)

#print axioms validTargetColoring_of_minChunkwise
#print axioms finiteDenseH4_of_minChunkwise_validTargetColoring

/-- A primitive artifact-independent fingerprint for chunking universal terminal cases.
It is only a partition key: collisions are harmless because every chunk theorem is still
universal over all valid target states in its residue class. -/
def stateFingerprint (W : Finset (Finset (Fin 13))) : ℕ :=
  ∑ A ∈ W, ∑ v ∈ A, 2 ^ v.val

/-- One primitive terminal chunk.  In a reduction file the arithmetic modulo and
residue would be instantiated numerically and this body inlined; no catalog key,
cursor, row list, or artifact hash occurs in the proposition. -/
def HValidTargetColoringChunk (C r : ℕ) : Prop :=
  ∀ W : Finset (Finset (Fin 13)),
    (∀ u ∈ W, 3 ≤ u.card ∧ u.card ≤ 5) ∧
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card ≤ 1) ∧
      (∑ u ∈ W, if u.card = 3 then 2 else if u.card = 4 then 5 else 9) ≤ 23 →
    6 ≤ W.card ∧ W.card ≤ 11 ∧ 12 ≤ (W.biUnion id).card →
    stateFingerprint W % C = r →
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      (A ∈ W ∨ A.card = 2 ∧ ∀ U ∈ W, (A ∩ U).card ≤ 1) →
      (B ∈ W ∨ B.card = 2 ∧ ∀ U ∈ W, (B ∩ U).card ≤ 1) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

/-- Residue chunks are mathematically complete for any positive modulus.  This is the
small assembly theorem that lets a deep reduction tree reuse the same primitive shape
without exposing artifact identities. -/
theorem validTargetColoring_of_chunkwise {C : ℕ} (hC : 0 < C)
    (hchunks : ∀ r, r < C → HValidTargetColoringChunk C r) :
    HValidTargetColoring := by
  intro W hvalid hdims
  exact hchunks (stateFingerprint W % C) (Nat.mod_lt _ hC) W hvalid hdims rfl

theorem finiteDenseH4_of_chunkwise_validTargetColoring {C : ℕ} (hC : 0 < C)
    (hchunks : ∀ r, r < C → HValidTargetColoringChunk C r) :
    FiniteH4ExactLeafInterface.FiniteDenseH4 :=
  finiteDenseH4_of_validTargetColoring (validTargetColoring_of_chunkwise hC hchunks)

#print axioms finiteDenseH4_of_chunkwise_validTargetColoring


#print axioms finiteDenseH4_of_validTargetColoring

end PrimitiveTerminalSurface
