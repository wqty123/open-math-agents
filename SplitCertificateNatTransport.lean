import SplitCertificateSoundness
import HindmanSplitColoring

/-!
Transport split certificates from `Fin 12` positions to positive natural positions `1,...,12`.
This is the exact coordinate system used by the Hindman one-point and enlarged-line extensions.
-/

namespace SplitCertificateNatTransport

open Finset
open scoped Classical
open SplitCertSoundness
open HindmanSplitColoring

/-- Positive-position embedding of the twelve residual vertices. -/
def posEmbedding : Fin 12 ↪ ℕ where
  toFun i := i.val + 1
  inj' := by
    intro i j h
    apply Fin.ext
    exact Nat.succ.inj h

/-- Preimage of a natural-position finset under `posEmbedding`. -/
def posPreimage (A : Finset ℕ) : Finset (Fin 12) :=
  Finset.univ.filter fun i => posEmbedding i ∈ A

theorem posPreimage_map (A : Finset (Fin 12)) :
    posPreimage (A.map posEmbedding) = A := by
  ext i
  simp [posPreimage]

/-- Completion family represented in positive natural positions. -/
def natCompletionFamily (blocks : List Nat) : Finset (Finset ℕ) :=
  (completionFamily 12 blocks).image (Finset.map posEmbedding)

/-- Transport the semantic soundness theorem to natural positions. -/
theorem exists_natPositive_splitColoring_of_splitCertificateOK
    (blocks colors : List Nat)
    (h : SplitCert.splitCertificateOK 12 12 blocks colors = true) :
    ∃ c : Finset ℕ → ℕ,
      (∀ A ∈ natCompletionFamily blocks, c A < 12) ∧
      (∀ A ∈ natCompletionFamily blocks, Split A (c A)) ∧
      (∀ A ∈ natCompletionFamily blocks, ∀ B ∈ natCompletionFamily blocks,
        A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) := by
  classical
  obtain ⟨c0,hpal,hspl,hprop⟩ :=
    exists_splitColoring_of_splitCertificateOK 12 12 blocks colors h
  refine ⟨fun A => c0 (posPreimage A), ?_, ?_, ?_⟩
  · intro A hA
    rw [natCompletionFamily] at hA
    rcases Finset.mem_image.mp hA with ⟨A0,hA0,rfl⟩
    change c0 (posPreimage (A0.map posEmbedding)) < 12
    rw [posPreimage_map]
    exact hpal A0 hA0
  · intro A hA
    rw [natCompletionFamily] at hA
    rcases Finset.mem_image.mp hA with ⟨A0,hA0,rfl⟩
    change Split (A0.map posEmbedding) (c0 (posPreimage (A0.map posEmbedding)))
    rw [posPreimage_map]
    rcases hspl A0 hA0 with low | high
    · right
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i,hi,rfl⟩
      exact low i hi
    · left
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i,hi,rfl⟩
      exact high i hi
  · intro A hA B hB hne hmeet
    rw [natCompletionFamily] at hA hB
    rcases Finset.mem_image.mp hA with ⟨A0,hA0,rfl⟩
    rcases Finset.mem_image.mp hB with ⟨B0,hB0,rfl⟩
    change c0 (posPreimage (A0.map posEmbedding)) ≠ c0 (posPreimage (B0.map posEmbedding))
    rw [posPreimage_map, posPreimage_map]
    have hne0 : A0 ≠ B0 := by
      intro h
      exact hne (congrArg (Finset.map posEmbedding) h)
    have hmeet0 : (A0 ∩ B0).Nonempty := by
      rw [← Finset.map_inter] at hmeet
      rcases hmeet with ⟨x,hx⟩
      rcases Finset.mem_map.mp hx with ⟨i,hi,rfl⟩
      exact ⟨i,hi⟩
    exact hprop A0 hA0 B0 hB0 hne0 hmeet0


/-- Points in the transported completion family are exactly bounded positive positions. -/
theorem mem_natCompletionFamily_pos_bound {blocks : List Nat} {A : Finset ℕ}
    (hA : A ∈ natCompletionFamily blocks) {x : ℕ} (hx : x ∈ A) :
    1 ≤ x ∧ x ≤ 12 := by
  rw [natCompletionFamily] at hA
  rcases Finset.mem_image.mp hA with ⟨A0,hA0,rfl⟩
  rcases Finset.mem_map.mp hx with ⟨i,hi,rfl⟩
  exact ⟨Nat.succ_pos i.val, Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)⟩

#print axioms exists_natPositive_splitColoring_of_splitCertificateOK

end SplitCertificateNatTransport
