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




/-- Private padding size is determined directly by primal block size and exact-cover degree. -/
theorem private_card_eq_block_sub_incidentTypes
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (i : Fin 6) :
    (privateVertices A i).card = (A i).card - (incidentTypes A i).card := by
  have h := block_card_eq_incidentTypes_add_private A hlin i
  omega

#print axioms E19IncidencePBD.private_card_eq_block_sub_incidentTypes

/-- Vertex support of the six blocks. -/
def support6 (A : Fin 6 → Finset (Fin 13)) : Finset (Fin 13) :=
  (Finset.univ : Finset (Fin 6)).biUnion A

/-- Shared support vertices: those belonging to at least two blocks. -/
def sharedSupport (A : Fin 6 → Finset (Fin 13)) : Finset (Fin 13) :=
  (support6 A).filter fun z => 2 ≤ (incSet A z).card

/-- Private support vertices: those belonging to exactly one block. -/
def privateSupport (A : Fin 6 → Finset (Fin 13)) : Finset (Fin 13) :=
  (support6 A).filter fun z => ¬ 2 ≤ (incSet A z).card

theorem mem_support6 {A : Fin 6 → Finset (Fin 13)} {z : Fin 13} :
    z ∈ support6 A ↔ ∃ i : Fin 6, z ∈ A i := by
  simp [support6]

theorem sharedSupport_image_eq_incTypes
    (A : Fin 6 → Finset (Fin 13)) :
    (sharedSupport A).image (incSet A) = incTypes A := by
  ext q
  constructor
  · intro hq
    obtain ⟨z, hz, hzq⟩ := Finset.mem_image.mp hq
    have hcard : 2 ≤ (incSet A z).card := (Finset.mem_filter.mp hz).2
    subst hzq
    exact mem_incTypes.mpr ⟨hcard, z, rfl⟩
  · intro hq
    obtain ⟨hcard, z, hzq⟩ := mem_incTypes.mp hq
    have hzsupport : z ∈ support6 A := by
      have hq2 : 2 ≤ q.card := hcard
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < q.card)
      have hzi : z ∈ A i := by
        apply mem_incSet.mp
        rw [← hzq]
        exact hi
      exact mem_support6.mpr ⟨i, hzi⟩
    apply Finset.mem_image.mpr
    refine ⟨z, ?_, hzq.symm⟩
    apply Finset.mem_filter.mpr
    exact ⟨hzsupport, by rw [← hzq]; exact hcard⟩

theorem card_sharedSupport_eq_card_incTypes
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1) :
    (sharedSupport A).card = (incTypes A).card := by
  rw [← sharedSupport_image_eq_incTypes A]
  symm
  apply Finset.card_image_iff.mpr
  intro z hz w hw hzw
  apply eq_of_incSet_eq_of_two_le_card A hlin ?_ hzw
  exact (Finset.mem_filter.mp hz).2

#print axioms E19IncidencePBD.card_sharedSupport_eq_card_incTypes


/-- Union of the per-block private vertex sets. -/
def privateUnion (A : Fin 6 → Finset (Fin 13)) : Finset (Fin 13) :=
  (Finset.univ : Finset (Fin 6)).biUnion fun i => privateVertices A i

theorem privateUnion_eq_privateSupport
    (A : Fin 6 → Finset (Fin 13)) :
    privateUnion A = privateSupport A := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, -, hzi⟩ := Finset.mem_biUnion.mp hz
    have hzAi : z ∈ A i := (Finset.mem_filter.mp hzi).1
    have hpriv : ¬ 2 ≤ (incSet A z).card := (Finset.mem_filter.mp hzi).2
    apply Finset.mem_filter.mpr
    exact ⟨mem_support6.mpr ⟨i, hzAi⟩, hpriv⟩
  · intro hz
    obtain ⟨hzsupp, hpriv⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, hzAi⟩ := mem_support6.mp hzsupp
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨hzAi, hpriv⟩

theorem privateVertices_pairwise_disjoint
    (A : Fin 6 → Finset (Fin 13)) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)) (fun i => privateVertices A i) := by
  intro i _hi j _hj hij
  apply Finset.disjoint_left.mpr
  intro z hzi hzj
  have hzAi : z ∈ A i := (Finset.mem_filter.mp hzi).1
  have hzAj : z ∈ A j := (Finset.mem_filter.mp hzj).1
  have hi : i ∈ incSet A z := mem_incSet.mpr hzAi
  have hj : j ∈ incSet A z := mem_incSet.mpr hzAj
  have hgt : 1 < (incSet A z).card := Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩
  have h2 : 2 ≤ (incSet A z).card := by omega
  exact (Finset.mem_filter.mp hzj).2 h2

theorem card_privateUnion_eq_sum_privateVertices
    (A : Fin 6 → Finset (Fin 13)) :
    (privateUnion A).card =
      ∑ i : Fin 6, (privateVertices A i).card := by
  unfold privateUnion
  rw [Finset.card_biUnion (privateVertices_pairwise_disjoint A)]

#print axioms E19IncidencePBD.privateUnion_eq_privateSupport
#print axioms E19IncidencePBD.card_privateUnion_eq_sum_privateVertices



/-- Vertices having exactly incidence type `q`. -/
abbrev typedVertices (A : Fin 6 → Finset (Fin 13)) (q : Finset (Fin 6)) :=
  {z : Fin 13 // incSet A z = q}

instance typedVerticesFinite (A : Fin 6 → Finset (Fin 13)) (q : Finset (Fin 6)) :
    Finite (typedVertices A q) :=
  Finite.of_injective Subtype.val Subtype.val_injective

noncomputable instance typedVerticesFintype (A : Fin 6 → Finset (Fin 13)) (q : Finset (Fin 6)) :
    Fintype (typedVertices A q) := Fintype.ofFinite _

/-- Every size-at-least-two incidence type that occurs has exactly one vertex. -/
theorem card_typedVertices_eq_one_of_mem_incTypes
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    {q : Finset (Fin 6)} (hq : q ∈ incTypes A) :
    Fintype.card (typedVertices A q) = 1 := by
  obtain ⟨hcard, z, hzq⟩ := mem_incTypes.mp hq
  let x0 : typedVertices A q := ⟨z, hzq.symm⟩
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨x0, ?_⟩
  intro y
  apply Subtype.ext
  have hyq : incSet A y.1 = q := y.2
  have hzz : incSet A z = incSet A y.1 := by
    rw [← hzq, hyq]
  have hzy : z = y.1 := eq_of_incSet_eq_of_two_le_card A hlin (by rw [← hzq]; exact hcard) hzz
  exact hzy.symm

/-- A size-at-least-two type absent from `incTypes` has no vertex. -/
theorem card_typedVertices_eq_zero_of_not_mem_incTypes
    (A : Fin 6 → Finset (Fin 13))
    {q : Finset (Fin 6)}
    (hcard : 2 ≤ q.card) (hq : q ∉ incTypes A) :
    Fintype.card (typedVertices A q) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  constructor
  intro x
  apply hq
  exact mem_incTypes.mpr ⟨hcard, x.1, x.2.symm⟩

#print axioms E19IncidencePBD.card_typedVertices_eq_one_of_mem_incTypes
#print axioms E19IncidencePBD.card_typedVertices_eq_zero_of_not_mem_incTypes


/-- Shared incidence types completely determine all size-at-least-two type populations. -/
theorem typed_count_eq_of_card_ge_two_of_incTypes_eq
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (htypes : incTypes rep = incTypes inp)
    (q : Finset (Fin 6)) (hcard : 2 ≤ q.card) :
    Fintype.card (typedVertices rep q) = Fintype.card (typedVertices inp q) := by
  by_cases hq : q ∈ incTypes rep
  · have hqinp : q ∈ incTypes inp := by rwa [htypes] at hq
    rw [card_typedVertices_eq_one_of_mem_incTypes rep hrep hq]
    rw [card_typedVertices_eq_one_of_mem_incTypes inp hinp hqinp]
  · have hq' : q ∉ incTypes inp := by rw [← htypes]; exact hq
    rw [card_typedVertices_eq_zero_of_not_mem_incTypes rep hcard hq]
    rw [card_typedVertices_eq_zero_of_not_mem_incTypes inp hcard hq']

#print axioms E19IncidencePBD.typed_count_eq_of_card_ge_two_of_incTypes_eq



/-- Singleton incidence-type populations are exactly the corresponding private padding counts. -/
theorem card_typedVertices_singleton_eq_privateVertices
    (A : Fin 6 → Finset (Fin 13)) (i : Fin 6) :
    Fintype.card (typedVertices A {i}) = (privateVertices A i).card := by
  rw [Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter fun z : Fin 13 => incSet A z = {i}) = privateVertices A i := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, privateVertices]
    constructor
    · intro h
      have hzi : z ∈ A i := mem_incSet.mp (by rw [h]; simp)
      refine ⟨hzi, ?_⟩
      intro htwo
      rw [h] at htwo
      simp at htwo
    · intro hz
      obtain ⟨hzi, hpriv⟩ := hz
      apply Finset.ext
      intro j
      constructor
      · intro hj
        rw [Finset.mem_singleton]
        by_contra hne
        have hiz : i ∈ incSet A z := mem_incSet.mpr hzi
        have htwo : 1 < (incSet A z).card :=
          Finset.one_lt_card.mpr ⟨j, hj, i, hiz, hne⟩
        exact hpriv htwo
      · intro hj
        simp only [Finset.mem_singleton] at hj
        subst hj
        exact mem_incSet.mpr hzi
  rw [hfilter]

#print axioms E19IncidencePBD.card_typedVertices_singleton_eq_privateVertices

/-- Empty incidence-type vertices are exactly vertices outside the support. -/
theorem card_typedVertices_empty_eq
    (A : Fin 6 → Finset (Fin 13)) :
    Fintype.card (typedVertices A ∅) = 13 - (support6 A).card := by
  rw [Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter fun z : Fin 13 => incSet A z = ∅) =
        Finset.univ \ support6 A := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, true_and]
    constructor
    · intro h hz
      obtain ⟨i, hzi⟩ := mem_support6.mp hz
      have hi : i ∈ incSet A z := mem_incSet.mpr hzi
      rw [h] at hi
      simp at hi
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      apply h
      exact mem_support6.mpr ⟨i, mem_incSet.mp hi⟩
  rw [hfilter]
  rw [Finset.card_univ_sdiff]
  simp

#print axioms E19IncidencePBD.card_typedVertices_empty_eq


/-- Full population equality supplied to the global permutation theorem.

Once the shared exact-cover types agree, it remains only to check each private singleton
count and the total support size; every other incidence-type population follows. -/
theorem typed_count_eq_of_transport_data
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (htypes : incTypes rep = incTypes inp)
    (hprivate : ∀ i : Fin 6,
      (privateVertices rep i).card = (privateVertices inp i).card)
    (hsupport : (support6 rep).card = (support6 inp).card)
    (q : Finset (Fin 6)) :
    Fintype.card (typedVertices rep q) = Fintype.card (typedVertices inp q) := by
  by_cases hq0 : q = ∅
  · subst q
    rw [card_typedVertices_empty_eq, card_typedVertices_empty_eq, hsupport]
  · by_cases hq2 : 2 ≤ q.card
    · exact typed_count_eq_of_card_ge_two_of_incTypes_eq rep inp hrep hinp htypes q hq2
    · have hq1 : q.card = 1 := by
        have hpos : 0 < q.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hq0)
        omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hq1
      rw [card_typedVertices_singleton_eq_privateVertices,
        card_typedVertices_singleton_eq_privateVertices, hprivate i]

#print axioms E19IncidencePBD.typed_count_eq_of_transport_data


/-- The finite partition lemma: equality of every incidence-type population gives a
global incidence-preserving permutation. -/
theorem exists_perm_preserving_incSet
    (rep inp : Fin 6 → Finset (Fin 13))
    (hcount : ∀ q : Finset (Fin 6),
      Fintype.card (typedVertices rep q) = Fintype.card (typedVertices inp q)) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ z : Fin 13,
      incSet inp (σ z) = incSet rep z := by
  let piece : ∀ q : Finset (Fin 6), typedVertices rep q ≃ typedVertices inp q :=
    fun q => Fintype.equivOfCardEq (hcount q)
  let mid :
      (Σ q : Finset (Fin 6), typedVertices rep q) ≃
      (Σ q : Finset (Fin 6), typedVertices inp q) :=
    Equiv.sigmaCongrRight piece
  let σ : Fin 13 ≃ Fin 13 :=
    (Equiv.sigmaFiberEquiv (incSet rep)).symm.trans
      (mid.trans (Equiv.sigmaFiberEquiv (incSet inp)))
  refine ⟨σ, ?_⟩
  intro z
  change incSet inp ((Equiv.sigmaFiberEquiv (incSet inp))
    (mid ((Equiv.sigmaFiberEquiv (incSet rep)).symm z))) = incSet rep z
  rw [show (Equiv.sigmaFiberEquiv (incSet rep)).symm z =
    ⟨incSet rep z, ⟨z, rfl⟩⟩ from rfl]
  change incSet inp ((Equiv.sigmaFiberEquiv (incSet inp))
    (mid ⟨incSet rep z, ⟨z, rfl⟩⟩)) = incSet rep z
  rw [show mid ⟨incSet rep z, ⟨z, rfl⟩⟩ =
    ⟨incSet rep z, piece (incSet rep z) ⟨z, rfl⟩⟩ from rfl]
  change incSet inp ((piece (incSet rep z) ⟨z, rfl⟩).1) = incSet rep z
  exact (piece (incSet rep z) ⟨z, rfl⟩).2

lemma mem_block_perm_of_incSet
    {rep inp : Fin 6 → Finset (Fin 13)} {σ : Fin 13 ≃ Fin 13}
    (hσ : ∀ z : Fin 13, incSet inp (σ z) = incSet rep z)
    (z : Fin 13) (i : Fin 6) :
    σ z ∈ inp i ↔ z ∈ rep i := by
  have h := hσ z
  constructor
  · intro hz
    have : i ∈ incSet inp (σ z) := mem_incSet.mpr hz
    have : i ∈ incSet rep z := by rwa [h] at this
    exact mem_incSet.mp this
  · intro hz
    have : i ∈ incSet rep z := mem_incSet.mpr hz
    have : i ∈ incSet inp (σ z) := by rwa [← h] at this
    exact mem_incSet.mp this

/-- Equal incidence-type populations transport all six blocks exactly. -/
theorem exists_perm_transport_blocks
    (rep inp : Fin 6 → Finset (Fin 13))
    (hcount : ∀ q : Finset (Fin 6),
      Fintype.card (typedVertices rep q) = Fintype.card (typedVertices inp q)) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin 6,
      (rep i).map σ.toEmbedding = inp i := by
  rcases exists_perm_preserving_incSet rep inp hcount with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  intro i
  apply Finset.ext
  intro z
  constructor
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
    exact (mem_block_perm_of_incSet hσ w i).mpr hw
  · intro hz
    apply Finset.mem_map.mpr
    refine ⟨σ.symm z, (mem_block_perm_of_incSet hσ (σ.symm z) i).mp ?_, ?_⟩
    · rwa [σ.apply_symm_apply] at *
    · exact σ.apply_symm_apply z

/-- Complete geometric transport interface: canonical exact-cover type, matching private
padding counts, and matching support cardinality imply an exact vertex permutation of
all six primal blocks. -/
theorem exists_perm_transport_blocks_of_transport_data
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (htypes : incTypes rep = incTypes inp)
    (hprivate : ∀ i : Fin 6,
      (privateVertices rep i).card = (privateVertices inp i).card)
    (hsupport : (support6 rep).card = (support6 inp).card) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin 6,
      (rep i).map σ.toEmbedding = inp i := by
  apply exists_perm_transport_blocks
  intro q
  exact typed_count_eq_of_transport_data rep inp hrep hinp htypes hprivate hsupport q

#print axioms E19IncidencePBD.exists_perm_transport_blocks_of_transport_data

/-- Exact support decomposition used by the padding certificate: support vertices are
precisely the exact-cover types plus all private padding vertices. -/
theorem support_card_eq_incTypes_add_sum_private
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1) :
    (support6 A).card =
      (incTypes A).card + ∑ i : Fin 6, (privateVertices A i).card := by
  have hpart := Finset.card_filter_add_card_filter_not
    (fun z => 2 ≤ (incSet A z).card) (s := support6 A)
  have hsh := card_sharedSupport_eq_card_incTypes A hlin
  have hpu := card_privateUnion_eq_sum_privateVertices A
  have hunion := privateUnion_eq_privateSupport A
  have hpriv : (privateSupport A).card = ∑ i : Fin 6, (privateVertices A i).card := by
    rw [← hunion]
    exact hpu
  calc
    (support6 A).card = (sharedSupport A).card + (privateSupport A).card := by
      exact hpart.symm
    _ = (incTypes A).card + (privateSupport A).card := by
      rw [hsh]
    _ = (incTypes A).card + ∑ i : Fin 6, (privateVertices A i).card := by
      rw [hpriv]

#print axioms E19IncidencePBD.support_card_eq_incTypes_add_sum_private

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

/-- Support equality is forced by equal exact-cover types and equal private padding counts. -/
theorem support_card_eq_of_core_data
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (htypes : incTypes rep = incTypes inp)
    (hprivate : ∀ i : Fin 6,
      (privateVertices rep i).card = (privateVertices inp i).card) :
    (support6 rep).card = (support6 inp).card := by
  rw [support_card_eq_incTypes_add_sum_private rep hrep,
    support_card_eq_incTypes_add_sum_private inp hinp, htypes]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact hprivate i

/-- Minimized geometric transport interface.  Once the exact-cover types and the six
private padding counts agree, a global vertex permutation transports all six blocks. -/
theorem exists_perm_transport_blocks_of_core_data
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (htypes : incTypes rep = incTypes inp)
    (hprivate : ∀ i : Fin 6,
      (privateVertices rep i).card = (privateVertices inp i).card) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin 6,
      (rep i).map σ.toEmbedding = inp i := by
  apply exists_perm_transport_blocks_of_transport_data rep inp hrep hinp htypes hprivate
  exact support_card_eq_of_core_data rep inp hrep hinp htypes hprivate

#print axioms E19IncidencePBD.support_card_eq_of_core_data
#print axioms E19IncidencePBD.exists_perm_transport_blocks_of_core_data



/-- Reindexing blocks by the inverse of a coordinate permutation acts by that permutation
on incidence sets. -/
theorem incSet_reindex
    (A : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) (z : Fin 13) :
    incSet (fun i => A (e.symm i)) z = (incSet A z).map e.toEmbedding := by
  ext j
  constructor
  · intro hj
    have hz : z ∈ A (e.symm j) := (mem_incSet (A := fun i => A (e.symm i))).mp hj
    rw [Finset.mem_map]
    refine ⟨e.symm j, mem_incSet.mpr hz, ?_⟩
    simp
  · intro hj
    rw [Finset.mem_map] at hj
    obtain ⟨i, hi, hij⟩ := hj
    have hz : z ∈ A i := (mem_incSet (A := A)).mp hi
    apply mem_incSet.mpr
    have hij' : j = e i := by
      change e i = j at hij
      exact hij.symm
    rw [hij']
    simp [hz]

/-- Consequently the whole incidence-type family is reindexed by the coordinate permutation. -/
theorem incTypes_reindex
    (A : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) :
    incTypes (fun i => A (e.symm i)) =
      (incTypes A).image (fun q => q.map e.toEmbedding) := by
  classical
  ext q
  constructor
  · intro hq
    rw [incTypes, Finset.mem_filter, Finset.mem_image] at hq
    obtain ⟨⟨z, -, hzq⟩, hcard⟩ := hq
    rw [incTypes, Finset.mem_image]
    refine ⟨incSet A z, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩
      · have hqnew : q = (incSet A z).map e.toEmbedding := by
          rw [← hzq]
          exact incSet_reindex A e z
        rw [hqnew, Finset.card_map] at hcard
        exact hcard
    · exact (incSet_reindex A e z).symm.trans hzq
  · intro hq
    rw [Finset.mem_image] at hq
    obtain ⟨q0, hq0, hqeq⟩ := hq
    rw [incTypes, Finset.mem_filter, Finset.mem_image] at hq0
    obtain ⟨⟨z, -, hzq0⟩, hcard⟩ := hq0
    rw [incTypes, Finset.mem_filter]
    constructor
    · rw [Finset.mem_image]
      refine ⟨z, Finset.mem_univ z, ?_⟩
      rw [incSet_reindex, hzq0]
      exact hqeq
    · rw [← hqeq, Finset.card_map]
      exact hcard

#print axioms E19IncidencePBD.incTypes_reindex


/-- Private vertices are unchanged as vertex sets when only block coordinates are reindexed. -/
theorem privateVertices_reindex
    (A : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) (i : Fin 6) :
    privateVertices (fun j => A (e.symm j)) i = privateVertices A (e.symm i) := by
  ext z
  simp [privateVertices, incSet_reindex, Finset.card_map]

#print axioms E19IncidencePBD.privateVertices_reindex


theorem support6_reindex
    (A : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) :
    support6 (fun j => A (e.symm j)) = support6 A := by
  ext z
  simp [support6]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨e.symm j, hj⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, by simpa using hi⟩

#print axioms E19IncidencePBD.support6_reindex

end E19IncidencePBD
