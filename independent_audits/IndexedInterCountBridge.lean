import E19m.SizeInterMaximality

open Finset
open SizeInterMaximality

namespace E19IndexedInterCountBridge

/-- Index-excluding intersection count over an indexed row representation. -/
def indexedInterCount (lines : List (Finset (Fin 13))) (i : Fin lines.length) : ℕ :=
  ∑ j : Fin lines.length,
    (if j ≠ i ∧ Intersects lines[j] lines[i] then 1 else 0)

/-- Line-equality-excluding intersection count represented as a list sum. -/
def listInterCount (lines : List (Finset (Fin 13))) (L : Finset (Fin 13)) : ℕ :=
  (lines.map fun m => if m ≠ L ∧ Intersects m L then 1 else 0).sum

theorem listInterCount_eq_finset_interCount
    {lines : List (Finset (Fin 13))} (hnodup : lines.Nodup) (L : Finset (Fin 13)) :
    listInterCount lines L = interCount lines.toFinset L := by
  unfold listInterCount interCount
  exact (List.sum_toFinset (fun m => if m ≠ L ∧ Intersects m L then 1 else 0) hnodup).symm

theorem image_get_eq_toFinset (lines : List (Finset (Fin 13))) :
    (Finset.univ.image fun i : Fin lines.length => lines.get i) = lines.toFinset := by
  ext m
  constructor
  · intro hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨i, _hi, rfl⟩
    exact List.mem_toFinset.mpr (List.get_mem lines i)
  · intro hm
    rw [Finset.mem_image]
    rw [List.mem_toFinset] at hm
    rcases List.mem_iff_get.mp hm with ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, hi⟩

/-- For a duplicate-free row list, index-exclusion and line-equality-exclusion give the
same count.  This is exactly where strict sortedness/injectivity of active rows enters
the indexed artifact bridge. -/
theorem indexedInterCount_eq_listInterCount
    {lines : List (Finset (Fin 13))} (hnodup : lines.Nodup) (i : Fin lines.length) :
    indexedInterCount lines i = listInterCount lines lines[i] := by
  unfold indexedInterCount
  rw [listInterCount_eq_finset_interCount hnodup]
  rw [← image_get_eq_toFinset lines]
  unfold interCount
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j _hj
    have hcond : (j ≠ i ∧ Intersects lines[j] lines[i]) ↔
        (lines[j] ≠ lines[i] ∧ Intersects lines[j] lines[i]) := by
      constructor
      · intro h
        refine ⟨?_, h.2⟩
        intro heq
        exact h.1 (hnodup.injective_get heq)
      · intro h
        refine ⟨?_, h.2⟩
        intro hji
        subst hji
        exact h.1 rfl
    exact if_congr hcond rfl rfl
  · intro a _ha b _hb hab
    exact hnodup.injective_get hab


#print axioms listInterCount_eq_finset_interCount
#print axioms indexedInterCount_eq_listInterCount

end E19IndexedInterCountBridge
