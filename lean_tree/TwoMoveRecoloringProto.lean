import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
Standalone kernel-checkable prototype for the explicit two-move recoloring pattern.
No uniformity or linearity is needed: the hypotheses are exactly the color-class
uniqueness/disjointness facts used by the recoloring.
-/

namespace E19TwoMoveProto

open Finset
open scoped Classical

/-- If the explicit `(α,γ,B,E)` two-move pattern occurs, the coloring of `K.erase T`
extends to a proper coloring of `K` by `E:γ→α`, `B:α→γ`, and `T:α`. -/
theorem two_move_recolor {n : ℕ}
    (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) (hTK : T ∈ K)
    (c : {A // A ∈ K.erase T} → Fin n)
    (hc : ∀ A B : {A // A ∈ K.erase T}, A ≠ B →
      (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (α γ : Fin n) (B E : {A // A ∈ K.erase T})
    (hαγ : α ≠ γ)
    (hcB : c B = α) (hcE : c E = γ)
    (hBT : (T ∩ B.1).Nonempty)
    (hBuniq : ∀ X : {A // A ∈ K.erase T}, c X = α →
      (T ∩ X.1).Nonempty → X = B)
    (hEB : (B.1 ∩ E.1).Nonempty)
    (hEuniq : ∀ X : {A // A ∈ K.erase T}, c X = γ →
      (B.1 ∩ X.1).Nonempty → X = E)
    (hET : Disjoint E.1 T)
    (hαE : ∀ X : {A // A ∈ K.erase T}, c X = α → X ≠ B → Disjoint E.1 X.1) :
    ∃ c' : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B := by
  let c' : K → Fin n := fun X =>
    if hT : X.1 = T then α
    else if hB : X.1 = B.1 then γ
    else if hE : X.1 = E.1 then α
    else c ⟨X.1, mem_erase.mpr ⟨hT, X.2⟩⟩
  refine ⟨c', ?_⟩
  have hBneT : B.1 ≠ T := (mem_erase.mp B.2).1
  have hEneT : E.1 ≠ T := (mem_erase.mp E.2).1
  have hBEne : B ≠ E := by
    intro h
    apply hαγ
    calc α = c B := hcB.symm
      _ = c E := by rw [h]
      _ = γ := hcE
  have hBEv : E.1 ≠ B.1 := fun h => hBEne (Subtype.ext h.symm)
  intro X Y hXY hinter heq
  have hXYv : X.1 ≠ Y.1 := fun e => hXY (Subtype.ext e)
  by_cases hXT : X.1 = T <;> by_cases hYT : Y.1 = T
  · exact hXYv (hXT.trans hYT.symm)
  · -- `X = T`, `Y ≠ T`.
    by_cases hYB : Y.1 = B.1
    · simp only [c', dif_pos hXT, dif_neg hYT, dif_pos hYB] at heq
      exact hαγ heq
    · by_cases hYE : Y.1 = E.1
      · -- `E` is disjoint from `T`.
        have hTE : (T ∩ E.1).Nonempty := by simpa [hXT, hYE] using hinter
        have hETi : (E.1 ∩ T).Nonempty := by rwa [inter_comm] at hTE
        exact not_disjoint_iff_nonempty_inter.mpr hETi hET
      · let Y' : {A // A ∈ K.erase T} := ⟨Y.1, mem_erase.mpr ⟨hYT, Y.2⟩⟩
        have hcY : c Y' = α := by
          have : c' Y = c Y' := by
            simp [c', hYT, hYB, hYE, Y']
          have hXc : c' X = α := by simp [c', hXT]
          exact this.symm.trans (heq.symm.trans hXc)
        have hYTB : (T ∩ Y'.1).Nonempty := by simpa [hXT] using hinter
        have hYeqB := hBuniq Y' hcY hYTB
        exact hYB (congrArg Subtype.val hYeqB)
  · -- `X ≠ T`, `Y = T`; symmetric to the previous case.
    by_cases hXB : X.1 = B.1
    · have hXc : c' X = γ := by simp [c', hXT, hXB, hBneT]
      have hYc : c' Y = α := by simp [c', hYT]
      exact hαγ (hYc.symm.trans (heq.symm.trans hXc))
    · by_cases hXE : X.1 = E.1
      · simp only [c', dif_neg hXT, dif_pos hYT, dif_neg hXB, dif_pos hXE] at heq
        have hinter' : (E.1 ∩ T).Nonempty := by
          simpa [inter_comm, hYT, hXE] using hinter
        exact not_disjoint_iff_nonempty_inter.mpr hinter' hET
      · let X' : {A // A ∈ K.erase T} := ⟨X.1, mem_erase.mpr ⟨hXT, X.2⟩⟩
        have hcX : c X' = α := by
          have : c' X = c X' := by
            simp [c', hXT, hXB, hXE, X']
          have hYc : c' Y = α := by simp [c', hYT]
          exact this.symm.trans (heq.trans hYc)
        have hXTB : (T ∩ X'.1).Nonempty := by
          have : (Y.1 ∩ X.1).Nonempty := by simpa [inter_comm] using hinter
          simpa [hYT] using this
        have hXeqB := hBuniq X' hcX hXTB
        exact hXB (congrArg Subtype.val hXeqB)
  · -- Neither `X` nor `Y` is `T`.
    by_cases hXB : X.1 = B.1 <;> by_cases hYB : Y.1 = B.1
    · exact hXYv (hXB.trans hYB.symm)
    · -- `X = B`, so its new color is `γ`.
      by_cases hYE : Y.1 = E.1
      · have hXc : c' X = γ := by simp [c', hXT, hXB, hBneT]
        have hYc : c' Y = α := by simp [c', hYT, hYB, hYE, hEneT, hBEv]
        exact hαγ (hYc.symm.trans (heq.symm.trans hXc))
      · let Y' : {A // A ∈ K.erase T} := ⟨Y.1, mem_erase.mpr ⟨hYT, Y.2⟩⟩
        have hcY : c Y' = γ := by
          have : c' Y = c Y' := by
            simp [c', hYT, hYB, hYE, Y']
          have hXc : c' X = γ := by simp [c', hXT, hXB, hBneT]
          exact this.symm.trans (heq.symm.trans hXc)
        have hBY : (B.1 ∩ Y'.1).Nonempty := by simpa [hXB] using hinter
        have hYeqE := hEuniq Y' hcY hBY
        exact hYE (congrArg Subtype.val hYeqE)
    · -- `Y = B`, symmetric.
      by_cases hXE : X.1 = E.1
      · have hXc : c' X = α := by simp [c', hXT, hXB, hXE, hEneT, hBEv]
        have hYc : c' Y = γ := by simp [c', hYT, hYB, hBneT]
        exact hαγ (hXc.symm.trans (heq.trans hYc))
      · let X' : {A // A ∈ K.erase T} := ⟨X.1, mem_erase.mpr ⟨hXT, X.2⟩⟩
        have hcX : c X' = γ := by
          have : c' X = c X' := by
            simp [c', hXT, hXB, hXE, X']
          have hYc : c' Y = γ := by simp [c', hYT, hYB, hBneT]
          exact this.symm.trans (heq.trans hYc)
        have hBX : (B.1 ∩ X'.1).Nonempty := by
          have : (Y.1 ∩ X.1).Nonempty := by simpa [inter_comm] using hinter
          simpa [hYB] using this
        have hXeqE := hEuniq X' hcX hBX
        exact hXE (congrArg Subtype.val hXeqE)
    · -- Neither block is `B`.
      by_cases hXE : X.1 = E.1 <;> by_cases hYE : Y.1 = E.1
      · exact hXYv (hXE.trans hYE.symm)
      · -- `X = E`; its new color is `α`, and no other `α` block meets `E`.
        let Y' : {A // A ∈ K.erase T} := ⟨Y.1, mem_erase.mpr ⟨hYT, Y.2⟩⟩
        have hcY : c Y' = α := by
          have : c' Y = c Y' := by
            simp [c', hYT, hYB, hYE, Y']
          have hXc : c' X = α := by simp [c', hXT, hXB, hXE, hEneT, hBEv]
          exact this.symm.trans (heq.symm.trans hXc)
        have hYneB : Y' ≠ B := fun h => hYB (congrArg Subtype.val h)
        have hdisj := hαE Y' hcY hYneB
        have hEY : (E.1 ∩ Y'.1).Nonempty := by simpa [hXE] using hinter
        exact not_disjoint_iff_nonempty_inter.mpr hEY hdisj
      · -- `Y = E`, symmetric.
        let X' : {A // A ∈ K.erase T} := ⟨X.1, mem_erase.mpr ⟨hXT, X.2⟩⟩
        have hcX : c X' = α := by
          have : c' X = c X' := by
            simp [c', hXT, hXB, hXE, X']
          have hYc : c' Y = α := by simp [c', hYT, hYB, hYE, hEneT, hBEv]
          exact this.symm.trans (heq.trans hYc)
        have hXneB : X' ≠ B := fun h => hXB (congrArg Subtype.val h)
        have hdisj := hαE X' hcX hXneB
        have hEX : (E.1 ∩ X'.1).Nonempty := by
          have : (Y.1 ∩ X.1).Nonempty := by simpa [inter_comm] using hinter
          simpa [hYE] using this
        exact not_disjoint_iff_nonempty_inter.mpr hEX hdisj
      · -- Neither is special: use the original proper coloring.
        let X' : {A // A ∈ K.erase T} := ⟨X.1, mem_erase.mpr ⟨hXT, X.2⟩⟩
        let Y' : {A // A ∈ K.erase T} := ⟨Y.1, mem_erase.mpr ⟨hYT, Y.2⟩⟩
        have hXc : c' X = c X' := by simp [c', hXT, hXB, hXE, X']
        have hYc : c' Y = c Y' := by simp [c', hYT, hYB, hYE, Y']
        have hcc : c X' = c Y' := by
          rw [← hXc, ← hYc]; exact heq
        have hne' : X' ≠ Y' := fun h =>
          hXYv (show X.1 = Y.1 from (congrArg Subtype.val h : X'.1 = Y'.1))
        exact hc X' Y' hne' hinter hcc

end E19TwoMoveProto
