import Mathlib.Data.List.Basic

/-!
Balanced lookup trees for rows stored in generated scan catalogs.

The tree is only a kernel-time indexing structure.  Soundness never depends on ordering or
balance: every successful lookup is proved to be a row occurring in `rows`.
-/

namespace E19LowcliqueRowTree

inductive RowTree where
  | empty
  | node (idx : Nat) (row : List Nat) (left right : RowTree)

def lookup : RowTree → Nat → Option (List Nat)
  | .empty, _ => none
  | .node i row l r, x =>
    if x = i then some row
    else if x < i then lookup l x
    else lookup r x

def rows : RowTree → List (List Nat)
  | .empty => []
  | .node _ row l r => row :: rows l ++ rows r

theorem lookup_mem_rows {t : RowTree} {x : Nat} {row : List Nat} :
    lookup t x = some row → row ∈ rows t := by
  induction t with
  | empty =>
      intro h
      contradiction
  | node i v l r ihl ihr =>
      intro h
      simp only [lookup] at h
      by_cases hi : x = i
      · rw [if_pos hi] at h
        cases h
        simp [rows]
      · rw [if_neg hi] at h
        by_cases hlt : x < i
        · rw [if_pos hlt] at h
          have hm := ihl h
          simp only [rows]
          exact List.mem_cons_of_mem v (List.mem_append_left (rows r) hm)
        · rw [if_neg hlt] at h
          have hm := ihr h
          simp only [rows]
          exact List.mem_cons_of_mem v (List.mem_append_right (rows l) hm)

end E19LowcliqueRowTree
