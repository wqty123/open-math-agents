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

theorem petalVertex_lo_ne_hi (i : Fin 6) :
    petalVertex i false ≠ petalVertex i true := by
  fin_cases i <;> simp [petalVertex, petalLo, petalHi]

theorem eq_of_same_coord_of_transversal
    (A : Finset (Fin 13))
    (htrans : ∀ i : Fin 6, ¬ (petalLo i ∈ A ∧ petalHi i ∈ A))
    {i : Fin 6} {s t : Bool}
    (hs : petalVertex i s ∈ A) (ht : petalVertex i t ∈ A) :
    petalVertex i s = petalVertex i t := by
  cases s <;> cases t
  · rfl
  · have hp : petalLo i ∈ A ∧ petalHi i ∈ A := ⟨hs, ht⟩
    exact False.elim ((htrans i) hp)
  · have hp : petalLo i ∈ A ∧ petalHi i ∈ A := ⟨ht, hs⟩
    exact False.elim ((htrans i) hp)
  · rfl

/-- Full logical compatibility interface at cardinality level: if blocks avoid the center and
are petal-transversal, then linearity is equivalent to the absence of two distinct same-sign
agreement coordinates.  The forward direction is the theorem above; this is the converse. -/
theorem linear_of_no_two_agreements
    (A B : Finset (Fin 13))
    (hA0 : (0 : Fin 13) ∉ A)
    (hAtrans : ∀ i : Fin 6, ¬ (petalLo i ∈ A ∧ petalHi i ∈ A))
    (hagree : ∀ i j : Fin 6, i ≠ j →
      ¬ ((∃ s : Bool, petalVertex i s ∈ A ∧ petalVertex i s ∈ B) ∧
         (∃ s : Bool, petalVertex j s ∈ A ∧ petalVertex j s ∈ B))) :
    (A ∩ B).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rcases Finset.mem_inter.mp ha with ⟨haA, haB⟩
  rcases Finset.mem_inter.mp hb with ⟨hbA, hbB⟩
  by_contra hab
  have ha0 : a ≠ 0 := fun h => hA0 (h ▸ haA)
  have hb0 : b ≠ 0 := fun h => hA0 (h ▸ hbA)
  obtain ⟨ia, sa, hsa⟩ := exists_petal_vertex_of_ne_zero ha0
  obtain ⟨ib, sb, hsb⟩ := exists_petal_vertex_of_ne_zero hb0
  have hia : ∃ s : Bool, petalVertex ia s ∈ A ∧ petalVertex ia s ∈ B := by
    refine ⟨sa, ?_, ?_⟩ <;> rwa [← hsa]
  have hib : ∃ s : Bool, petalVertex ib s ∈ A ∧ petalVertex ib s ∈ B := by
    refine ⟨sb, ?_, ?_⟩ <;> rwa [← hsb]
  by_cases hcoord : ia = ib
  · subst ib
    have hpa : petalVertex ia sa ∈ A := by rwa [← hsa]
    have hpb : petalVertex ia sb ∈ A := by rwa [← hsb]
    have heq := eq_of_same_coord_of_transversal A hAtrans hpa hpb
    exact hab (by rw [hsa, hsb, heq])
  · exact hagree ia ib hcoord ⟨hia, hib⟩

/-- Boolean-vector compatibility iff, stated directly at the linear-hypergraph cardinality
interface. -/
theorem linear_iff_no_two_agreements
    (A B : Finset (Fin 13))
    (hA0 : (0 : Fin 13) ∉ A)
    (hAtrans : ∀ i : Fin 6, ¬ (petalLo i ∈ A ∧ petalHi i ∈ A)) :
    (A ∩ B).card ≤ 1 ↔
      ∀ i j : Fin 6, i ≠ j →
        ¬ ((∃ s : Bool, petalVertex i s ∈ A ∧ petalVertex i s ∈ B) ∧
           (∃ s : Bool, petalVertex j s ∈ A ∧ petalVertex j s ∈ B)) := by
  constructor
  · intro hlin
    exact agreement_count_le_one_of_linear A B hlin
  · intro hagree
    exact linear_of_no_two_agreements A B hA0 hAtrans hagree

end E19Core13SignedCompat
