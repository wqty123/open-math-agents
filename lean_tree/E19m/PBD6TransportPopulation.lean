import E19m.IncidencePBD
import E19m.IncidencePerm

/-!
Population bridge for census→padding transport.

Once the exact-cover/design part is aligned, size≥2 incidence populations are already
equal.  This file reduces the remaining input to per-index private-count equality; the
empty (outside-support) population then follows from the support cardinality identity.
-/

open Finset
open scoped Classical

namespace E19PBD6TransportPopulation

open E19IncidencePBD

/-- Vertices private to block `i` are exactly the vertices of singleton incidence type `{i}`. -/
theorem card_privateVertices_eq_typed_singleton
    (A : Fin 6 → Finset (Fin 13)) (i : Fin 6) :
    (privateVertices A i).card = Fintype.card (typedVertices A {i}) := by
  classical
  let e : {z : Fin 13 // z ∈ privateVertices A i} ≃ typedVertices A {i} :=
    { toFun := fun z => ⟨z.1, incSet_eq_singleton_of_private A z.2⟩
      invFun := fun x => ⟨x.1, by
        have hxinc : incSet A x.1 = {i} := x.2
        have hi_mem : i ∈ incSet A x.1 := by rw [hxinc]; simp
        have hxAi : x.1 ∈ A i := mem_incSet.mp hi_mem
        have hnot : ¬ 2 ≤ (incSet A x.1).card := by rw [hxinc]; simp
        exact Finset.mem_filter.mpr ⟨hxAi, hnot⟩⟩
      left_inv := by intro z; rfl
      right_inv := by intro x; rfl }
  calc
    (privateVertices A i).card = Fintype.card {z : Fin 13 // z ∈ privateVertices A i} := by
      rw [Fintype.card_coe]
    _ = Fintype.card (typedVertices A {i}) := Fintype.card_congr e

/-- Vertices outside the six-block support are exactly the empty incidence type. -/
def typedEmptyEquiv (A : Fin 6 → Finset (Fin 13)) :
    typedVertices A ∅ ≃ {z : Fin 13 // z ∉ support6 A} where
  toFun x := ⟨x.1, by
    intro hz
    obtain ⟨i, hi⟩ := mem_support6.mp hz
    have hiq : i ∈ incSet A x.1 := mem_incSet.mpr hi
    rw [x.2] at hiq
    simp at hiq⟩
  invFun z := ⟨z.1, by
    ext i
    simp only [mem_incSet, Finset.notMem_empty, iff_false]
    intro hi
    exact z.2 (mem_support6.mpr ⟨i, hi⟩)⟩
  left_inv := by intro x; rfl
  right_inv := by intro z; rfl

theorem card_typed_empty (A : Fin 6 → Finset (Fin 13)) :
    Fintype.card (typedVertices A ∅) = 13 - (support6 A).card := by
  classical
  calc
    Fintype.card (typedVertices A ∅) = Fintype.card {z : Fin 13 // z ∉ support6 A} :=
      Fintype.card_congr (typedEmptyEquiv A)
    _ = 13 - (support6 A).card := by
      rw [Fintype.card_subtype_compl]
      rw [Fintype.card_subtype]
      simp

/-- Shared-design equality plus private-count equality gives equality of every one of
the 64 incidence-type populations.  The empty type is inferred from total support size. -/
theorem typed_count_eq_all_of_private_eq
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (htypes : incTypes rep = incTypes inp)
    (hpriv : ∀ i : Fin 6, (privateVertices rep i).card = (privateVertices inp i).card)
    (q : Finset (Fin 6)) :
    Fintype.card (typedVertices rep q) = Fintype.card (typedVertices inp q) := by
  classical
  by_cases h2 : 2 ≤ q.card
  · exact typed_count_eq_of_card_ge_two_of_incTypes_eq rep inp hrep hinp htypes q h2
  · by_cases h1 : q.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [← card_privateVertices_eq_typed_singleton rep i]
      rw [← card_privateVertices_eq_typed_singleton inp i]
      exact hpriv i
    · have hq0 : q.card = 0 := by omega
      have hqempty : q = ∅ := Finset.card_eq_zero.mp hq0
      subst hqempty
      have hsum : (∑ i : Fin 6, (privateVertices rep i).card) =
          ∑ i : Fin 6, (privateVertices inp i).card := by
        exact Finset.sum_congr rfl fun i _ => hpriv i
      have hsrep := support_card_eq_incTypes_add_sum_private rep hrep
      have hsinp := support_card_eq_incTypes_add_sum_private inp hinp
      have hsupp : (support6 rep).card = (support6 inp).card := by
        rw [hsrep, hsinp, htypes, hsum]
      rw [card_typed_empty rep, card_typed_empty inp, hsupp]

/-- Convert population equality to the duplicate `IncidencePerm` subtype formulation.
The two definitions are definitionally the same subtype. -/
theorem incidencePerm_count_eq_all_of_private_eq
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (htypes : incTypes rep = incTypes inp)
    (hpriv : ∀ i : Fin 6, (privateVertices rep i).card = (privateVertices inp i).card)
    (q : Finset (Fin 6)) :
    Fintype.card (E19IncidencePerm.typedVertices rep q) =
      Fintype.card (E19IncidencePerm.typedVertices inp q) :=
  typed_count_eq_all_of_private_eq rep inp hrep hinp htypes hpriv q

/-- Direct corollary: exact vertex transport of all six blocks. -/
theorem exists_perm_transport_blocks_of_private_eq
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (htypes : incTypes rep = incTypes inp)
    (hpriv : ∀ i : Fin 6, (privateVertices rep i).card = (privateVertices inp i).card) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin 6,
      (rep i).map σ.toEmbedding = inp i :=
  E19IncidencePerm.exists_perm_transport_blocks rep inp
    (incidencePerm_count_eq_all_of_private_eq rep inp hrep hinp htypes hpriv)

#print axioms typed_count_eq_all_of_private_eq
#print axioms exists_perm_transport_blocks_of_private_eq

end E19PBD6TransportPopulation
