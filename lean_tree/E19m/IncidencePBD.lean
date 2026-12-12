import Mathlib

/-!
Incidence exact-cover structure of six pairwise-intersecting linear blocks.

If six blocks are pairwise intersecting but pairwise linear (intersection at most one
vertex), then for every pair of distinct block indices `i,j` there is a unique incidence
type containing both indices.  Thus the nonempty vertex incidence types form a pairwise
balanced exact cover of the edges of `K6`.
-/

namespace E19IncidencePBD

open Finset
open scoped Classical

def incSet (A : Fin 6 → Finset (Fin 13)) (z : Fin 13) : Finset (Fin 6) :=
  (Finset.univ : Finset (Fin 6)).filter fun i => z ∈ A i

lemma mem_incSet {A : Fin 6 → Finset (Fin 13)} {z : Fin 13} {i : Fin 6} :
    i ∈ incSet A z ↔ z ∈ A i := by
  simp [incSet]

/-- Two distinct vertices can occur together in at most one of the six blocks.  In dual
form: their incidence sets intersect in at most one block index. -/
theorem incSet_inter_card_le_one
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    {z w : Fin 13} (hzw : z ≠ w) :
    (incSet A z ∩ incSet A w).card ≤ 1 := by
  by_contra hnot
  have hgt : 1 < (incSet A z ∩ incSet A w).card := Nat.lt_of_not_ge hnot
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
  have hzi : z ∈ A i := mem_incSet.mp (Finset.mem_inter.mp hi).1
  have hwi : w ∈ A i := mem_incSet.mp (Finset.mem_inter.mp hi).2
  have hzj : z ∈ A j := mem_incSet.mp (Finset.mem_inter.mp hj).1
  have hwj : w ∈ A j := mem_incSet.mp (Finset.mem_inter.mp hj).2
  have hzi' : z ∈ A i ∩ A j := Finset.mem_inter.mpr ⟨hzi, hzj⟩
  have hwi' : w ∈ A i ∩ A j := Finset.mem_inter.mpr ⟨hwi, hwj⟩
  have hgt2 : 1 < (A i ∩ A j).card :=
    Finset.one_lt_card.mpr ⟨z, hzi', w, hwi', hzw⟩
  exact not_lt_of_ge (hlin i j hij) hgt2

/-- Exact-cover property: every pair of distinct block indices occurs in exactly one
vertex incidence type. -/
theorem incSet_pair_unique
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).Nonempty)
    {i j : Fin 6} (hij : i ≠ j) :
    ∃! q : Finset (Fin 6),
      i ∈ q ∧ j ∈ q ∧ ∃ z : Fin 13, q = incSet A z := by
  obtain ⟨z, hz⟩ := hpair i j hij
  have hzi : z ∈ A i := (Finset.mem_inter.mp hz).1
  have hzj : z ∈ A j := (Finset.mem_inter.mp hz).2
  refine ⟨incSet A z, ⟨mem_incSet.mpr hzi, mem_incSet.mpr hzj, z, rfl⟩, ?_⟩
  intro q hq
  obtain ⟨hiq, hjq, zq, rfl⟩ := hq
  have hzqi : zq ∈ A i := mem_incSet.mp hiq
  have hzqj : zq ∈ A j := mem_incSet.mp hjq
  have hzeq : zq = z := by
    by_contra hne
    have hzqij : zq ∈ A i ∩ A j := Finset.mem_inter.mpr ⟨hzqi, hzqj⟩
    have hzij : z ∈ A i ∩ A j := Finset.mem_inter.mpr ⟨hzi, hzj⟩
    have hgt : 1 < (A i ∩ A j).card :=
      Finset.one_lt_card.mpr ⟨zq, hzqij, z, hzij, hne⟩
    exact not_lt_of_ge (hlin i j hij) hgt
  rw [hzeq]


/-- The exact-cover blocks: all vertex incidence types of size at least two. -/
def incTypes (A : Fin 6 → Finset (Fin 13)) : Finset (Finset (Fin 6)) :=
  ((Finset.univ : Finset (Fin 13)).image fun z => incSet A z).filter fun q => 2 ≤ q.card

lemma mem_incTypes {A : Fin 6 → Finset (Fin 13)} {q : Finset (Fin 6)} :
    q ∈ incTypes A ↔ 2 ≤ q.card ∧ ∃ z : Fin 13, q = incSet A z := by
  constructor
  · intro h
    obtain ⟨himg, hcard⟩ := Finset.mem_filter.mp h
    obtain ⟨z, -, hzq⟩ := Finset.mem_image.mp himg
    exact ⟨hcard, z, hzq.symm⟩
  · rintro ⟨hcard, z, hzq⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hcard⟩
    exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hzq.symm⟩

/-- Packaged PBD exact-cover property of the size-at-least-two incidence types. -/
theorem incTypes_exact_cover
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).Nonempty)
    {i j : Fin 6} (hij : i ≠ j) :
    ∃! q : Finset (Fin 6),
      q ∈ incTypes A ∧ i ∈ q ∧ j ∈ q := by
  obtain ⟨q, ⟨hiq, hjq, zq, hzq⟩, huniq⟩ := incSet_pair_unique A hlin hpair hij
  have hqcard : 2 ≤ q.card := Finset.one_lt_card.mpr ⟨i, hiq, j, hjq, hij⟩
  have hqmem : q ∈ incTypes A := mem_incTypes.mpr ⟨hqcard, zq, hzq⟩
  refine ⟨q, ⟨hqmem, hiq, hjq⟩, ?_⟩
  intro q' hq'
  obtain ⟨hq'mem, hiq', hjq'⟩ := hq'
  obtain ⟨_, zq', hzq'⟩ := mem_incTypes.mp hq'mem
  have hp : i ∈ q' ∧ j ∈ q' ∧ ∃ z : Fin 13, q' = incSet A z :=
    ⟨hiq', hjq', zq', hzq'⟩
  exact huniq q' hp

#print axioms E19IncidencePBD.incTypes_exact_cover


/-- Distinct exact-cover blocks overlap in at most one block index. -/
theorem incTypes_inter_card_le_one
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    {q r : Finset (Fin 6)}
    (hq : q ∈ incTypes A) (hr : r ∈ incTypes A) (hqr : q ≠ r) :
    (q ∩ r).card ≤ 1 := by
  obtain ⟨_, zq, hzq⟩ := mem_incTypes.mp hq
  obtain ⟨_, zr, hzr⟩ := mem_incTypes.mp hr
  have hzwr : zq ≠ zr := by
    intro hzw
    apply hqr
    rw [hzq, hzr, hzw]
  rw [hzq, hzr]
  exact incSet_inter_card_le_one A hlin hzwr

#print axioms E19IncidencePBD.incTypes_inter_card_le_one

#print axioms E19IncidencePBD.incSet_inter_card_le_one
#print axioms E19IncidencePBD.incSet_pair_unique

end E19IncidencePBD
