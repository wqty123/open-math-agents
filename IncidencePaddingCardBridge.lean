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



/-- Vertices with incidence type of size at least two are uniquely determined by that type. -/
theorem eq_of_incSet_eq_of_two_le_card
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    {z w : Fin 13}
    (hcard : 2 ≤ (incSet A z).card)
    (h : incSet A z = incSet A w) : z = w := by
  by_contra hne
  have hsubset : incSet A z ⊆ incSet A z ∩ incSet A w := by
    intro x hx
    apply Finset.mem_inter.mpr
    refine ⟨hx, ?_⟩
    rw [← h]
    exact hx
  have hle2 : 2 ≤ (incSet A z ∩ incSet A w).card :=
    hcard.trans (Finset.card_le_card hsubset)
  have hle1 := incSet_inter_card_le_one A hlin hne
  omega

#print axioms E19IncidencePBD.eq_of_incSet_eq_of_two_le_card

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



/-- Shared vertices of block `i`: vertices whose incidence type has size at least two. -/
def sharedVertices (A : Fin 6 → Finset (Fin 13)) (i : Fin 6) : Finset (Fin 13) :=
  (A i).filter fun z => 2 ≤ (incSet A z).card

/-- Private vertices of block `i`, in the incidence-type sense. -/
def privateVertices (A : Fin 6 → Finset (Fin 13)) (i : Fin 6) : Finset (Fin 13) :=
  (A i).filter fun z => ¬ 2 ≤ (incSet A z).card

/-- Exact-cover types incident with block index `i`. -/
def incidentTypes (A : Fin 6 → Finset (Fin 13)) (i : Fin 6) : Finset (Finset (Fin 6)) :=
  (incTypes A).filter fun q => i ∈ q

theorem shared_image_eq_incidentTypes
    (A : Fin 6 → Finset (Fin 13)) (i : Fin 6) :
    (sharedVertices A i).image (incSet A) = incidentTypes A i := by
  ext q
  constructor
  · intro hq
    obtain ⟨z, hz, hzq⟩ := Finset.mem_image.mp hq
    have hzAi : z ∈ A i := (Finset.mem_filter.mp hz).1
    have hcard : 2 ≤ (incSet A z).card := (Finset.mem_filter.mp hz).2
    subst hzq
    apply Finset.mem_filter.mpr
    constructor
    · exact mem_incTypes.mpr ⟨hcard, z, rfl⟩
    · exact mem_incSet.mpr hzAi
  · intro hq
    obtain ⟨hqtype, hqi⟩ := Finset.mem_filter.mp hq
    obtain ⟨hcard, z, hzq⟩ := mem_incTypes.mp hqtype
    have hzAi : z ∈ A i := by
      apply mem_incSet.mp
      rw [← hzq]
      exact hqi
    apply Finset.mem_image.mpr
    refine ⟨z, ?_, hzq.symm⟩
    apply Finset.mem_filter.mpr
    exact ⟨hzAi, by rw [← hzq]; exact hcard⟩

theorem card_shared_eq_card_incidentTypes
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (i : Fin 6) :
    (sharedVertices A i).card = (incidentTypes A i).card := by
  rw [← shared_image_eq_incidentTypes A i]
  symm
  apply Finset.card_image_iff.mpr
  intro z hz w hw hzw
  apply eq_of_incSet_eq_of_two_le_card A hlin ?_ hzw
  exact (Finset.mem_filter.mp hz).2

/-- Block size decomposes exactly as incident exact-cover types plus private vertices. -/
theorem block_card_eq_incidentTypes_add_private
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (i : Fin 6) :
    (A i).card = (incidentTypes A i).card + (privateVertices A i).card := by
  have hpart := Finset.card_filter_add_card_filter_not
    (fun z => 2 ≤ (incSet A z).card) (s := A i)
  have hsh := card_shared_eq_card_incidentTypes A hlin i
  unfold sharedVertices at hsh
  unfold privateVertices
  omega


/-- A private vertex of block `i` has exactly the singleton incidence type `{i}`. -/
theorem incSet_eq_singleton_of_private
    (A : Fin 6 → Finset (Fin 13)) {i : Fin 6} {z : Fin 13}
    (hz : z ∈ privateVertices A i) :
    incSet A z = {i} := by
  have hzAi : z ∈ A i := (Finset.mem_filter.mp hz).1
  have hnot : ¬ 2 ≤ (incSet A z).card := (Finset.mem_filter.mp hz).2
  have hi : i ∈ incSet A z := mem_incSet.mpr hzAi
  have hpos : 0 < (incSet A z).card := Finset.card_pos.mpr ⟨i, hi⟩
  have hcard1 : (incSet A z).card = 1 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
  have hia : i ∈ ({a} : Finset (Fin 6)) := by
    rw [← ha]
    exact hi
  have hai : a = i := (Finset.mem_singleton.mp hia).symm
  rw [ha, hai]

#print axioms E19IncidencePBD.incSet_eq_singleton_of_private

#print axioms E19IncidencePBD.block_card_eq_incidentTypes_add_private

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



/-- In any exact cover of the pairs of indices, distinct blocks automatically overlap in
at most one index.  This is the abstract reason the second PBD condition is redundant once
exactness is known. -/
theorem pairwise_inter_of_exact_cover
    (D : Finset (Finset (Fin 6)))
    (hcover : ∀ i j : Fin 6, i ≠ j → ∃! q : Finset (Fin 6),
      q ∈ D ∧ i ∈ q ∧ j ∈ q)
    {q r : Finset (Fin 6)}
    (hq : q ∈ D) (hr : r ∈ D) (hqr : q ≠ r) :
    (q ∩ r).card ≤ 1 := by
  by_contra hnot
  have hgt : 1 < (q ∩ r).card := Nat.lt_of_not_ge hnot
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨q0, hq0, huniq⟩ := hcover i j hij
  have hpq : q ∈ D ∧ i ∈ q ∧ j ∈ q :=
    ⟨hq, (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hj).1⟩
  have hpr : r ∈ D ∧ i ∈ r ∧ j ∈ r :=
    ⟨hr, (Finset.mem_inter.mp hi).2, (Finset.mem_inter.mp hj).2⟩
  have hqq0 : q = q0 := huniq q hpq
  have hrq0 : r = q0 := huniq r hpr
  exact hqr (hqq0.trans hrq0.symm)

#print axioms E19IncidencePBD.pairwise_inter_of_exact_cover

/-- Abstract pairwise balanced exact cover of the edges of `K6`. -/
def IsPBD6 (D : Finset (Finset (Fin 6))) : Prop :=
  (∀ q ∈ D, 2 ≤ q.card) ∧
  (∀ q ∈ D, ∀ r ∈ D, q ≠ r → (q ∩ r).card ≤ 1) ∧
  (∀ i j : Fin 6, i ≠ j → ∃! q : Finset (Fin 6),
    q ∈ D ∧ i ∈ q ∧ j ∈ q)

/-- The incidence types of six pairwise-intersecting linear blocks form a PBD(6). -/
theorem incTypes_isPBD6
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).Nonempty) :
    IsPBD6 (incTypes A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    exact (mem_incTypes.mp hq).1
  · intro q hq r hr hqr
    exact incTypes_inter_card_le_one A hlin hq hr hqr
  · intro i j hij
    exact incTypes_exact_cover A hlin hpair hij

#print axioms E19IncidencePBD.incTypes_isPBD6

#print axioms E19IncidencePBD.incTypes_exact_cover


#print axioms E19IncidencePBD.incTypes_inter_card_le_one

#print axioms E19IncidencePBD.incSet_inter_card_le_one
#print axioms E19IncidencePBD.incSet_pair_unique


end E19IncidencePBD

namespace E19IncidenceDegreeTransport

open Finset
open E19IncidencePBD

abbrev img (e : Fin 6 ≃ Fin 6) (W : Finset (Finset (Fin 6))) : Finset (Finset (Fin 6)) :=
  W.image (Finset.map e.toEmbedding)

theorem image_filter_mem (e : Fin 6 ≃ Fin 6) (W : Finset (Finset (Fin 6))) (i : Fin 6) :
    (W.filter fun q => i ∈ q).image (Finset.map e.toEmbedding)
      = (img e W).filter fun q => e i ∈ q := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hqW : q ∈ W := (Finset.mem_filter.mp hq).1
    have hiq : i ∈ q := (Finset.mem_filter.mp hq).2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨q, hqW, rfl⟩
    · exact Finset.mem_map.mpr ⟨i, hiq, rfl⟩
  · intro hx
    obtain ⟨hximg, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨q, hqW, rfl⟩ := Finset.mem_image.mp hximg
    have hiq : i ∈ q := by
      have hmem := Finset.mem_map.mp hxi
      obtain ⟨j, hj, hji⟩ := hmem
      have hji2 : j = i := e.injective hji
      exact hji2 ▸ hj
    apply Finset.mem_image.mpr
    refine ⟨q, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨hqW, hiq⟩

theorem card_incident_eq_image_filter (e : Fin 6 ≃ Fin 6) (W : Finset (Finset (Fin 6))) (i : Fin 6) :
    (W.filter fun q => i ∈ q).card
      = ((img e W).filter fun q => e i ∈ q).card := by
  have himg : ((W.filter fun q => i ∈ q).image (Finset.map e.toEmbedding)).card
      = ((img e W).filter fun q => e i ∈ q).card := by
    rw [image_filter_mem]
  have hc : ((W.filter fun q => i ∈ q).image (Finset.map e.toEmbedding)).card
      = (W.filter fun q => i ∈ q).card :=
    Finset.card_image_of_injOn (Finset.map_injective _).injOn
  omega

/-- Direct padding-degree interface: after a census relabeling sends `incTypes A` to the
canonical design `D`, the size of input block `A i` is the number of canonical design blocks
incident with `e i`, plus the number of singleton/private vertices of `A i`. -/
theorem block_card_eq_canonical_incident_add_private
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (e : Fin 6 ≃ Fin 6) (D : Finset (Finset (Fin 6))) (i : Fin 6)
    (hD : img e (incTypes A) = D) :
    (A i).card = (D.filter fun q => e i ∈ q).card + (privateVertices A i).card := by
  have h := block_card_eq_incidentTypes_add_private A hlin i
  unfold incidentTypes at h
  rw [card_incident_eq_image_filter e (incTypes A) i] at h
  rw [hD] at h
  exact h

end E19IncidenceDegreeTransport

