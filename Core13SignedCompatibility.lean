import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
Prototype for the signed-compatibility half of the core13 transversal model.
-/

namespace E19Core13SignedCompat

open Finset
open scoped Classical

def petalLo (i : Fin 6) : Fin 13 :=
  match i.1 with
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | _ => 11

def petalHi (i : Fin 6) : Fin 13 :=
  match i.1 with
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | _ => 12

/-- Boolean-sign endpoint of petal `i`; `false` is low and `true` is high. -/
def petalVertex (i : Fin 6) (s : Bool) : Fin 13 :=
  if s then petalHi i else petalLo i

theorem petalVertex_ne_of_ne_coord {i j : Fin 6} (hij : i ≠ j) (s t : Bool) :
    petalVertex i s ≠ petalVertex j t := by
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;> simp [petalVertex, petalLo, petalHi] at hij ⊢

theorem petalVertex_center_ne (i : Fin 6) (s : Bool) : petalVertex i s ≠ 0 := by
  fin_cases i <;> cases s <;> simp [petalVertex, petalLo, petalHi]

/-- Every nonzero vertex is the signed endpoint of a unique petal coordinate.
Uniqueness is not needed for the compatibility upper bound, but existence is the
shared-vertex-to-agreement direction. -/
theorem exists_petal_vertex_of_ne_zero {v : Fin 13} (hv : v ≠ 0) :
    ∃ i : Fin 6, ∃ s : Bool, v = petalVertex i s := by
  fin_cases v <;> simp at hv <;> decide

/-- Two same-sign agreements at distinct coordinates give two distinct shared vertices,
contradicting linearity. -/
theorem no_two_agreements_of_linear
    (A B : Finset (Fin 13)) (hlin : (A ∩ B).card ≤ 1)
    {i j : Fin 6} (hij : i ≠ j)
    (hi : ∃ s : Bool, petalVertex i s ∈ A ∧ petalVertex i s ∈ B)
    (hj : ∃ s : Bool, petalVertex j s ∈ A ∧ petalVertex j s ∈ B) :
    False := by
  rcases hi with ⟨s, hsA, hsB⟩
  rcases hj with ⟨t, htA, htB⟩
  have hsI : petalVertex i s ∈ A ∩ B := Finset.mem_inter.mpr ⟨hsA, hsB⟩
  have htI : petalVertex j t ∈ A ∩ B := Finset.mem_inter.mpr ⟨htA, htB⟩
  have hsame := Finset.card_le_one.mp hlin _ hsI _ htI
  exact petalVertex_ne_of_ne_coord hij s t hsame

/-- Thus, after representing blocks as signed partial vectors, linear compatibility implies
the same-sign agreement count is at most one.  The converse is immediate because every shared
non-center vertex yields an agreement coordinate by `exists_petal_vertex_of_ne_zero`. -/
theorem agreement_count_le_one_of_linear
    (A B : Finset (Fin 13)) (hlin : (A ∩ B).card ≤ 1) :
    ∀ i j : Fin 6, i ≠ j →
      ¬ ((∃ s : Bool, petalVertex i s ∈ A ∧ petalVertex i s ∈ B) ∧
         (∃ s : Bool, petalVertex j s ∈ A ∧ petalVertex j s ∈ B)) := by
  intro i j hij h
  exact no_two_agreements_of_linear A B hlin hij h.1 h.2

end E19Core13SignedCompat
