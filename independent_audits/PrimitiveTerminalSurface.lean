import E19m.SIFinalReductionScanInsertion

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

#print axioms finiteDenseH4_of_validTargetColoring

end PrimitiveTerminalSurface
