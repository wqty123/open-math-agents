import HindmanSupport12Reduction

/-!
# Permutation-based Hindman position transport

Unlike the canonical sorted support ordering, this module allows the residual twelve points to
be labelled by an arbitrary vertex permutation.  That is essential because split colourings may
exist only in a non-identity labelling.  The new/missing point is the vertex sent to `12` in
`Fin 13`, hence has Hindman position `13`.
-/

namespace HindmanPermutationTransport

open Finset
open scoped Classical
open HindmanSplitColoring
open HindmanSupport12Reduction

/-- One-based position induced by a vertex permutation. -/
def permPos (e : Fin 13 ≃ Fin 13) (x : Fin 13) : ℕ := (e x).val + 1

theorem permPos_injective (e : Fin 13 ≃ Fin 13) : Function.Injective (permPos e) := by
  intro x y hxy
  apply e.injective
  apply Fin.ext
  have hv : (e x).val + 1 = (e y).val + 1 := hxy
  omega

/-- Embedding of the thirteen geometric vertices into Hindman's natural-number positions. -/
def permEmbedding (e : Fin 13 ≃ Fin 13) : Fin 13 ↪ ℕ :=
  ⟨permPos e, permPos_injective e⟩

theorem permEmbedding_apply (e : Fin 13 ≃ Fin 13) (x : Fin 13) :
    permEmbedding e x = permPos e x := rfl

theorem permPos_eq_thirteen_iff (e : Fin 13 ≃ Fin 13) {v x : Fin 13}
    (hev : e v = 12) : permPos e x = 13 ↔ x = v := by
  constructor
  · intro hx
    have hval : (e x).val = 12 := by
      have : (e x).val + 1 = 13 := hx
      omega
    have hex : e x = 12 := Fin.ext hval
    have hev' : e v = 12 := hev
    have heq : e x = e v := hex.trans hev'.symm
    exact e.injective heq
  · intro hx
    subst x
    simp [permPos, hev]

theorem permPos_mem_range_of_ne (e : Fin 13 ≃ Fin 13) {v x : Fin 13}
    (hev : e v = 12) (hxv : x ≠ v) :
    1 ≤ permPos e x ∧ permPos e x ≤ 12 := by
  constructor
  · unfold permPos
    omega
  · by_contra hle
    have h13 : permPos e x = 13 := by
      have hlt : (e x).val < 13 := (e x).isLt
      unfold permPos at hle ⊢
      omega
    exact hxv ((permPos_eq_thirteen_iff e hev).mp h13)

/-- Every Hindman residual position `1,...,12` is represented by a vertex other than `v`. -/
theorem exists_vertex_permPos_eq (e : Fin 13 ≃ Fin 13) {v : Fin 13}
    (hev : e v = 12) {p : ℕ} (hp1 : 1 ≤ p) (hp12 : p ≤ 12) :
    ∃ x : Fin 13, x ≠ v ∧ permPos e x = p := by
  let z : Fin 13 := ⟨p - 1, by omega⟩
  refine ⟨e.symm z, ?_, ?_⟩
  · intro hxv
    have hz : z = e v := by
      rw [← hxv]
      simp
    have hzval : z.val = 12 := by
      rw [hz, hev]
      rfl
    dsimp [z] at hzval
    omega
  · unfold permPos
    simp [z]
    omega

/-- Pointwise split predicate in the ordering induced by a vertex permutation. -/
def PermSplit (e : Fin 13 ≃ Fin 13) (A : Finset (Fin 13)) (c : ℕ) : Prop :=
  (∀ x ∈ A, c < permPos e x) ∨ (∀ x ∈ A, permPos e x ≤ c)

theorem split_map_permEmbedding {e : Fin 13 ≃ Fin 13} {A : Finset (Fin 13)} {c : ℕ}
    (h : PermSplit e A c) :
    HindmanSplitColoring.Split (A.map (permEmbedding e)) c := by
  rcases h with hhigh | hlow
  · left
    intro y hy
    obtain ⟨x, hxA, hxy⟩ := Finset.mem_map.mp hy
    rw [← hxy]
    exact hhigh x hxA
  · right
    intro y hy
    obtain ⟨x, hxA, hxy⟩ := Finset.mem_map.mp hy
    rw [← hxy]
    exact hlow x hxA

/-- Geometric version of Hindman's shifted colour. -/
def permShiftColor (e : Fin 13 ≃ Fin 13) (A : Finset (Fin 13)) (c : ℕ) : ℕ :=
  if (∀ x ∈ A, permPos e x ≤ c) then c else if c = 0 then 12 else c - 1

theorem low_map_permEmbedding_iff (e : Fin 13 ≃ Fin 13) (A : Finset (Fin 13)) (c : ℕ) :
    HindmanSplitColoring.Low (A.map (permEmbedding e)) c ↔
      ∀ x ∈ A, permPos e x ≤ c := by
  constructor
  · intro h x hx
    exact h (permEmbedding e x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h y hy
    obtain ⟨x, hxA, hxy⟩ := Finset.mem_map.mp hy
    rw [← hxy]
    exact h x hxA

theorem shiftColor_map_permEmbedding (e : Fin 13 ≃ Fin 13) (A : Finset (Fin 13)) (c : ℕ) :
    shiftColor 12 (A.map (permEmbedding e)) c = permShiftColor e A c := by
  by_cases hlow : ∀ x ∈ A, permPos e x ≤ c
  · have hm : HindmanSplitColoring.Low (A.map (permEmbedding e)) c :=
      (low_map_permEmbedding_iff e A c).mpr hlow
    rw [HindmanSplitColoring.shiftColor_of_low hm]
    rw [permShiftColor, if_pos hlow]
  · have hm : ¬ HindmanSplitColoring.Low (A.map (permEmbedding e)) c := by
      intro h
      exact hlow ((low_map_permEmbedding_iff e A c).mp h)
    by_cases hz : c = 0
    · rw [hz] at hm ⊢
      rw [HindmanSplitColoring.shiftColor_of_not_low_of_zero hm]
      have h0 : ¬ (∀ x ∈ A, permPos e x ≤ 0) := by
        simpa [hz] using hlow
      rw [permShiftColor, if_neg h0, if_pos rfl]
    · rw [HindmanSplitColoring.shiftColor_of_not_low_of_pos hm hz]
      simp [permShiftColor, hlow, hz]

#print axioms exists_vertex_permPos_eq
#print axioms split_map_permEmbedding
#print axioms shiftColor_map_permEmbedding

end HindmanPermutationTransport
