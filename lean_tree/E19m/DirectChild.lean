import E19m.GroupBits

/-!
Direct-child semantics for anchored catalog nodes.
-/

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19Direct

/-- Insert an index into a sorted list.  Soundness only uses the membership equation, not sortedness. -/
def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

theorem mem_insertSorted {x a : ℕ} : ∀ {t : List ℕ},
    x ∈ insertSorted a t ↔ x = a ∨ x ∈ t
  | [] => by simp [insertSorted]
  | y :: ys => by
    unfold insertSorted
    by_cases h : a ≤ y
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_cons, mem_insertSorted]
      constructor
      · rintro (rfl | h')
        · exact Or.inr (Or.inl rfl)
        · rcases h' with rfl | h'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h')
      · intro hh
        rcases hh with haa | hyx | hys
        · exact Or.inr (Or.inl haa)
        · exact Or.inl hyx
        · exact Or.inr (Or.inr hys)

theorem mem_map_insertSorted {x a : ℕ} {f : ℕ → ℕ} {t : List ℕ} :
    x ∈ (insertSorted a t).map f ↔ x = f a ∨ x ∈ t.map f := by
  rw [List.mem_map, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases (mem_insertSorted.1 hy) with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, rfl⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨a, mem_insertSorted.2 (Or.inl rfl), rfl⟩
    · exact ⟨y, mem_insertSorted.2 (Or.inr hy), rfl⟩

/-- A catalog child formed by inserting candidate index `a` denotes exactly the insertion of that
candidate's decoded block into the parent state. -/
theorem stateOf_insertSorted (core candL : List ℕ) (a : ℕ) (t : List ℕ) :
    stateOf core candL (insertSorted a t) =
      insert (decode 13 (candL.getD a 0)) (stateOf core candL t) := by
  unfold stateOf blocksOf
  have hmem : ∀ x, x ∈ (core ++ (insertSorted a t).map (fun z => candL.getD z 0)) ↔
      x = candL.getD a 0 ∨ x ∈ (core ++ t.map (fun z => candL.getD z 0)) := by
    intro x
    rw [List.mem_append, List.mem_append]
    constructor
    · rintro (hc | hm)
      · exact Or.inr (Or.inl hc)
      · rcases (mem_map_insertSorted.1 hm) with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)
    · rintro (rfl | hc | hm)
      · exact Or.inr (mem_map_insertSorted.2 (Or.inl rfl))
      · exact Or.inl hc
      · exact Or.inr (mem_map_insertSorted.2 (Or.inr hm))
  have hfin : (core ++ (insertSorted a t).map (fun z => candL.getD z 0)).toFinset =
      insert (candL.getD a 0) (core ++ t.map (fun z => candL.getD z 0)).toFinset := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_insert]
    exact hmem x
  rw [hfin, Finset.image_insert]


end E19Direct
