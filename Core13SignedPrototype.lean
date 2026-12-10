import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
Standalone prototype for the exact signed-transversal structure of extensions of the
support-13 star core13.  The core blocks are `{0,1,2},{0,3,4},...,{0,11,12}`.
-/

namespace E19Core13SignedProto

open Finset
open scoped Classical

def core13Block (i : Fin 6) : Finset (Fin 13) :=
  match i.1 with
  | 0 => {0, 1, 2}
  | 1 => {0, 3, 4}
  | 2 => {0, 5, 6}
  | 3 => {0, 7, 8}
  | 4 => {0, 9, 10}
  | _ => {0, 11, 12}

def petalIndex (x : Fin 13) : Fin 6 :=
  match x.1 with
  | 1 | 2 => 0
  | 3 | 4 => 1
  | 5 | 6 => 2
  | 7 | 8 => 3
  | 9 | 10 => 4
  | _ => 5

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

theorem mem_core13Block_petal (x : Fin 13) (hx : x ≠ 0) :
    x ∈ core13Block (petalIndex x) ∧ (0 : Fin 13) ∈ core13Block (petalIndex x) := by
  fin_cases x <;> simp [petalIndex, core13Block] at hx ⊢

theorem petal_pair_mem_core (i : Fin 6) :
    petalLo i ∈ core13Block i ∧ petalHi i ∈ core13Block i ∧ petalLo i ≠ petalHi i := by
  fin_cases i <;> simp [petalLo, petalHi, core13Block]

theorem core13_support_univ :
    ((Finset.univ : Finset (Fin 6)).biUnion core13Block) = Finset.univ := by
  decide

/-- Generic linearity consequence: two distinct vertices of an extension cannot both lie in
any one core block. -/
theorem not_two_mem_of_linear
    (A : Finset (Fin 13))
    (hlin : ∀ i : Fin 6, A ≠ core13Block i → (A ∩ core13Block i).card ≤ 1)
    (hnotcore : ∀ i : Fin 6, A ≠ core13Block i)
    {u v : Fin 13} (hne : u ≠ v)
    (huA : u ∈ A) (hvA : v ∈ A)
    (i : Fin 6) (huC : u ∈ core13Block i) (hvC : v ∈ core13Block i) :
    False := by
  have hcap := hlin i (hnotcore i)
  have huI : u ∈ A ∩ core13Block i := Finset.mem_inter.mpr ⟨huA, huC⟩
  have hvI : v ∈ A ∩ core13Block i := Finset.mem_inter.mpr ⟨hvA, hvC⟩
  exact hne (Finset.card_le_one.mp hcap u huI v hvI)

/-- No non-core block can contain the star center. -/
theorem center_not_mem_of_linear
    (A : Finset (Fin 13)) (hA2 : 2 ≤ A.card)
    (hlin : ∀ i : Fin 6, A ≠ core13Block i → (A ∩ core13Block i).card ≤ 1)
    (hnotcore : ∀ i : Fin 6, A ≠ core13Block i) :
    (0 : Fin 13) ∉ A := by
  intro h0
  have hbig : 1 < A.card := by omega
  obtain ⟨x, hxA, hx0⟩ := Finset.exists_mem_ne hbig (0 : Fin 13)
  have hm := mem_core13Block_petal x hx0
  exact not_two_mem_of_linear A hlin hnotcore hx0 hxA h0 (petalIndex x) hm.1 hm.2

/-- Exact signed-transversal interface: an extension block avoids the center and uses at most
one endpoint from each petal pair. -/
theorem signed_transversal_interface
    (A : Finset (Fin 13)) (hA2 : 2 ≤ A.card)
    (hlin : ∀ i : Fin 6, A ≠ core13Block i → (A ∩ core13Block i).card ≤ 1)
    (hnotcore : ∀ i : Fin 6, A ≠ core13Block i) :
    (0 : Fin 13) ∉ A ∧
      ∀ i : Fin 6, ¬ (petalLo i ∈ A ∧ petalHi i ∈ A) := by
  refine ⟨center_not_mem_of_linear A hA2 hlin hnotcore, ?_⟩
  intro i hp
  have hm := petal_pair_mem_core i
  exact not_two_mem_of_linear A hlin hnotcore hm.2.2 hp.1 hp.2 i hm.1 hm.2.1

end E19Core13SignedProto
