import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
General signed-transversal compatibility interface for universal-star decompositions.

A petal vertex is a pair `(i,s)` where `i : Fin z` is the petal coordinate and `s : Bool` is the
low/high endpoint.  A block is a transversal when it contains at most one endpoint per petal.
Unlike `Core13SignedCompatibility.lean`, this prototype has a variable number `z` of petals.
-/

namespace E19UniversalStarSigned

open Finset
open scoped Classical

abbrev PetalVertex (z : ℕ) := Fin z × Bool

/-- A signed-transversal block uses at most one endpoint from each petal coordinate. -/
def IsTransversal {z : ℕ} (A : Finset (PetalVertex z)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b

/-- Coordinate `i` has a same-sign agreement when the same endpoint of petal `i` lies in both
blocks. -/
def Agreement {z : ℕ} (A B : Finset (PetalVertex z)) (i : Fin z) : Prop :=
  ∃ s : Bool, (i, s) ∈ A ∧ (i, s) ∈ B

theorem agreement_vertex_ne_of_ne_coord {z : ℕ} {i j : Fin z} (hij : i ≠ j)
    (s t : Bool) : (i, s) ≠ (j, t) := by
  intro h
  exact hij (Prod.mk.inj h).1

/-- Two distinct same-sign agreement coordinates produce two distinct shared vertices. -/
theorem no_two_agreements_of_linear
    {z : ℕ} (A B : Finset (PetalVertex z)) (hlin : (A ∩ B).card ≤ 1)
    {i j : Fin z} (hij : i ≠ j)
    (hi : Agreement A B i) (hj : Agreement A B j) :
    False := by
  rcases hi with ⟨s, hsA, hsB⟩
  rcases hj with ⟨t, htA, htB⟩
  have hsI : (i, s) ∈ A ∩ B := Finset.mem_inter.mpr ⟨hsA, hsB⟩
  have htI : (j, t) ∈ A ∩ B := Finset.mem_inter.mpr ⟨htA, htB⟩
  have hsame := Finset.card_le_one.mp hlin _ hsI _ htI
  exact agreement_vertex_ne_of_ne_coord hij s t hsame

/-- Linearity implies the signed compatibility rule. -/
theorem no_two_agreements_of_linear_all
    {z : ℕ} (A B : Finset (PetalVertex z)) (hlin : (A ∩ B).card ≤ 1) :
    ∀ i j : Fin z, i ≠ j → ¬ (Agreement A B i ∧ Agreement A B j) := by
  intro i j hij h
  exact no_two_agreements_of_linear A B hlin hij h.1 h.2

/-- Conversely, for transversal blocks, two distinct shared vertices would already give two
agreement coordinates: equal coordinates would force the vertices to be equal. -/
theorem linear_of_no_two_agreements
    {z : ℕ} (A B : Finset (PetalVertex z))
    (htransA : IsTransversal A)
    (hagree : ∀ i j : Fin z, i ≠ j → ¬ (Agreement A B i ∧ Agreement A B j)) :
    (A ∩ B).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rcases Finset.mem_inter.mp ha with ⟨haA, haB⟩
  rcases Finset.mem_inter.mp hb with ⟨hbA, hbB⟩
  by_contra hab
  by_cases hcoord : a.1 = b.1
  · exact hab (htransA a haA b hbA hcoord)
  · exact hagree a.1 b.1 hcoord ⟨⟨a.2, haA, haB⟩, ⟨b.2, hbA, hbB⟩⟩

/-- Exact generalized signed-vector compatibility criterion. -/
theorem linear_iff_no_two_agreements
    {z : ℕ} (A B : Finset (PetalVertex z))
    (htransA : IsTransversal A) :
    (A ∩ B).card ≤ 1 ↔
      ∀ i j : Fin z, i ≠ j → ¬ (Agreement A B i ∧ Agreement A B j) := by
  constructor
  · intro hlin
    exact no_two_agreements_of_linear_all A B hlin
  · intro hagree
    exact linear_of_no_two_agreements A B htransA hagree

end E19UniversalStarSigned
