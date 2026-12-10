import Order8CoverProfileGlue

/-!
Geometric derivation of the order-8 incidence-profile inputs.

The indexing-visible point-mask construction is used directly here.  Linearity makes shared
points injective as point-cliques, so dual incidence is literally the number of shared points
inside each geometric block.
-/

namespace E19Order8GeometricProfile

open Finset
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open E19Order8ArithmeticGlue

variable {α : Type*} [DecidableEq α]
variable (B : Fin 8 → Finset α)

/-- Shared points inside geometric block `i`. -/
def sharedPointsInBlock (i : Fin 8) : Finset α :=
  (B i).filter fun p => 2 ≤ (pointMask B p).card

/-- Private points inside geometric block `i`. -/
def privatePointsInBlock (i : Fin 8) : Finset α :=
  (B i).filter fun p => (pointMask B p).card = 1

lemma mem_sharedPointsInBlock {p : α} {i : Fin 8} :
    p ∈ sharedPointsInBlock B i ↔ p ∈ B i ∧ 2 ≤ (pointMask B p).card := by
  simp [sharedPointsInBlock]

/-- Point masks are injective on the shared points of one linear block. -/
theorem pointMask_injOn_sharedPointsInBlock
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1) (i : Fin 8) :
    Set.InjOn (pointMask B) (sharedPointsInBlock B i) := by
  intro p hp q hq hpq
  change p ∈ sharedPointsInBlock B i at hp
  change q ∈ sharedPointsInBlock B i at hq
  rw [mem_sharedPointsInBlock] at hp hq
  by_contra hne
  have hp2 : 1 < (pointMask B p).card := by omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hp2
  have hother : ∃ j ∈ pointMask B p, j ≠ i := by
    by_cases hai : a = i
    · refine ⟨b,hb,?_⟩
      intro hbi
      exact hab (hai.trans hbi.symm)
    · exact ⟨a,ha,hai⟩
  obtain ⟨j,hjp,hji⟩ := hother
  have hjpq : j ∈ pointMask B q := hpq ▸ hjp
  have hpj : p ∈ B j := by simpa [pointMask] using hjp
  have hqj : q ∈ B j := by simpa [pointMask] using hjpq
  have hpI : p ∈ B i ∩ B j := Finset.mem_inter.mpr ⟨hp.1,hpj⟩
  have hqI : q ∈ B i ∩ B j := Finset.mem_inter.mpr ⟨hq.1,hqj⟩
  have hle := linear i j hji.symm
  have hlt : 1 < (B i ∩ B j).card := Finset.one_lt_card.mpr ⟨p,hpI,q,hqI,hne⟩
  exact (not_lt_of_ge hle) hlt

/-- The point-cliques incident with block `i` are exactly the images of shared points in `i`. -/
theorem incident_pointCliques_eq_image_shared
    (i : Fin 8) :
    (pointCliqueCover B).filter (fun C => i ∈ C) =
      (sharedPointsInBlock B i).image (pointMask B) := by
  ext C
  constructor
  · intro hC
    have hCmem : C ∈ pointCliqueCover B := (Finset.mem_filter.mp hC).1
    have hiC : i ∈ C := (Finset.mem_filter.mp hC).2
    obtain ⟨p,hp,hCp⟩ := Finset.mem_image.mp hCmem
    have hpi : p ∈ B i := by
      have : i ∈ pointMask B p := by rwa [← hCp] at hiC
      simpa [pointMask] using this
    have hpshared : 2 ≤ (pointMask B p).card := (Finset.mem_filter.mp hp).2
    refine Finset.mem_image.mpr ⟨p,?_,hCp⟩
    exact (mem_sharedPointsInBlock B).mpr ⟨hpi,hpshared⟩
  · intro hC
    obtain ⟨p,hp,hCp⟩ := Finset.mem_image.mp hC
    have hpmem : p ∈ sharedCorePoints B := by
      have hp2 := ((mem_sharedPointsInBlock B).mp hp).2
      have hpcore : p ∈ corePoints B := by
        apply Finset.mem_biUnion.mpr
        exact ⟨i, Finset.mem_univ i, ((mem_sharedPointsInBlock B).mp hp).1⟩
      simp [sharedCorePoints, hpcore, hp2]
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨p,hpmem,hCp⟩
    · rw [← hCp]
      simpa [pointMask] using ((mem_sharedPointsInBlock B).mp hp).1

/-- Dual incidence of block `i` equals its number of shared points. -/
theorem incidenceAt_pointCliqueCover_eq_shared_card
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1) (i : Fin 8) :
    incidenceAt (pointCliqueCover B) i = (sharedPointsInBlock B i).card := by
  unfold incidenceAt
  rw [incident_pointCliques_eq_image_shared B i]
  exact Finset.card_image_of_injOn (pointMask_injOn_sharedPointsInBlock B linear i)

/-- The incidence profile is bounded by five when all geometric blocks have size at most five. -/
theorem incidenceList_le_five_of_block_sizes
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, (B i).card ≤ 5) :
    ∀ x ∈ incidenceList (pointCliqueCover B), x ≤ 5 := by
  intro x hx
  rw [incidenceList, List.mem_map] at hx
  obtain ⟨i,hi,rfl⟩ := hx
  rw [incidenceAt_pointCliqueCover_eq_shared_card B linear i]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (hsize i)

#print axioms incidenceList_le_five_of_block_sizes
#print axioms incidenceAt_pointCliqueCover_eq_shared_card



/-- Point masks are injective on all shared core points in a linear family. -/
theorem pointMask_injOn_sharedCorePoints
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1) :
    Set.InjOn (pointMask B) (sharedCorePoints B) := by
  intro p hp q hq hpq
  change p ∈ sharedCorePoints B at hp
  change q ∈ sharedCorePoints B at hq
  have hp2 : 2 ≤ (pointMask B p).card := (Finset.mem_filter.mp hp).2
  have hpgt : 1 < (pointMask B p).card := by omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hpgt
  by_contra hne
  have hjq : j ∈ pointMask B q := hpq ▸ hj
  have hiq : i ∈ pointMask B q := hpq ▸ hi
  have hpi : p ∈ B i := by simpa [pointMask] using hi
  have hpj : p ∈ B j := by simpa [pointMask] using hj
  have hqi : q ∈ B i := by simpa [pointMask] using hiq
  have hqj : q ∈ B j := by simpa [pointMask] using hjq
  have hpI : p ∈ B i ∩ B j := Finset.mem_inter.mpr ⟨hpi,hpj⟩
  have hqI : q ∈ B i ∩ B j := Finset.mem_inter.mpr ⟨hqi,hqj⟩
  have hle := linear i j hij
  have hlt : 1 < (B i ∩ B j).card := Finset.one_lt_card.mpr ⟨p,hpI,q,hqI,hne⟩
  exact (not_lt_of_ge hle) hlt

/-- The number of distinct point-cliques is exactly the number of shared geometric points. -/
theorem pointCliqueCover_card_eq_sharedCorePoints_card
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (pointCliqueCover B).card = (sharedCorePoints B).card := by
  unfold pointCliqueCover
  exact Finset.card_image_of_injOn (pointMask_injOn_sharedCorePoints B linear)

#print axioms pointCliqueCover_card_eq_sharedCorePoints_card

lemma pointMask_nonempty_of_mem_block {p : α} {i : Fin 8} (hp : p ∈ B i) :
    (pointMask B p).Nonempty := by
  refine ⟨i,?_⟩
  simpa [pointMask] using hp

theorem shared_union_private_eq_block (i : Fin 8) :
    sharedPointsInBlock B i ∪ privatePointsInBlock B i = B i := by
  ext p
  simp [sharedPointsInBlock, privatePointsInBlock]
  constructor
  · intro h
    rcases h with h|h <;> exact h.1
  · intro hp
    have hne := pointMask_nonempty_of_mem_block B hp
    have hpos : 0 < (pointMask B p).card := Finset.card_pos.mpr hne
    by_cases h2 : 2 ≤ (pointMask B p).card
    · left; exact ⟨hp,h2⟩
    · right
      exact ⟨hp,by omega⟩

theorem disjoint_shared_private_block (i : Fin 8) :
    Disjoint (sharedPointsInBlock B i) (privatePointsInBlock B i) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  have hs := (Finset.mem_filter.mp hp).2
  have hpv := (Finset.mem_filter.mp hq).2
  omega

theorem block_card_eq_shared_add_private (i : Fin 8) :
    (B i).card = (sharedPointsInBlock B i).card + (privatePointsInBlock B i).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_shared_private_block B i),
    shared_union_private_eq_block B i]

/-- Block size decomposes as point-clique incidence plus private padding. -/
theorem block_card_eq_incidence_add_private
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1) (i : Fin 8) :
    (B i).card = incidenceAt (pointCliqueCover B) i + (privatePointsInBlock B i).card := by
  rw [block_card_eq_shared_add_private B i,
    incidenceAt_pointCliqueCover_eq_shared_card B linear i]

#print axioms block_card_eq_incidence_add_private


/-- Points of the core support occurring in exactly one block. -/
def privateCorePoints : Finset α :=
  (corePoints B).filter fun p => (pointMask B p).card = 1

lemma pointMask_nonempty_of_mem_corePoints {p : α} (hp : p ∈ corePoints B) :
    (pointMask B p).Nonempty := by
  obtain ⟨i,hi,hpi⟩ := Finset.mem_biUnion.mp hp
  refine ⟨i,?_⟩
  simpa [pointMask] using hpi

/-- Shared and private points partition the geometric core support. -/
theorem shared_union_private_eq_corePoints :
    sharedCorePoints B ∪ privateCorePoints B = corePoints B := by
  ext p
  simp [sharedCorePoints, privateCorePoints]
  constructor
  · intro h
    rcases h with h|h <;> exact h.1
  · intro hp
    have hne := pointMask_nonempty_of_mem_corePoints B hp
    have hpos : 0 < (pointMask B p).card := Finset.card_pos.mpr hne
    by_cases h2 : 2 ≤ (pointMask B p).card
    · left; exact ⟨hp,h2⟩
    · right
      exact ⟨hp,by omega⟩

theorem disjoint_shared_private_core :
    Disjoint (sharedCorePoints B) (privateCorePoints B) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  have hs := (Finset.mem_filter.mp hp).2
  have hpv := (Finset.mem_filter.mp hq).2
  omega

theorem corePoints_card_eq_shared_add_private :
    (corePoints B).card = (sharedCorePoints B).card + (privateCorePoints B).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_shared_private_core B),
    shared_union_private_eq_corePoints]

#print axioms corePoints_card_eq_shared_add_private

/-- Global private points are the disjoint union of per-block private points. -/
theorem privateCorePoints_eq_biUnion :
    privateCorePoints B = (Finset.univ : Finset (Fin 8)).biUnion fun i => privatePointsInBlock B i := by
  ext p
  constructor
  · intro hp
    have hpcore : p ∈ corePoints B := (Finset.mem_filter.mp hp).1
    have hp1 : (pointMask B p).card = 1 := (Finset.mem_filter.mp hp).2
    obtain ⟨i,hi,hpi⟩ := Finset.mem_biUnion.mp hpcore
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simp [privatePointsInBlock, hpi, hp1]
  · intro hp
    obtain ⟨i,hi,hpi⟩ := Finset.mem_biUnion.mp hp
    have hpib : p ∈ B i := (Finset.mem_filter.mp hpi).1
    have hp1 : (pointMask B p).card = 1 := (Finset.mem_filter.mp hpi).2
    have hpcore : p ∈ corePoints B := by
      apply Finset.mem_biUnion.mpr
      exact ⟨i, Finset.mem_univ i, hpib⟩
    simp [privateCorePoints, hpcore, hp1]

theorem pairwiseDisjoint_privatePointsInBlock :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 8)) : Set (Fin 8))
      (fun i => privatePointsInBlock B i) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  have hp1 : (pointMask B p).card = 1 := (Finset.mem_filter.mp hpi).2
  have hpiB : p ∈ B i := (Finset.mem_filter.mp hpi).1
  have hpjB : p ∈ B j := (Finset.mem_filter.mp hpj).1
  have hiM : i ∈ pointMask B p := by simpa [pointMask] using hpiB
  have hjM : j ∈ pointMask B p := by simpa [pointMask] using hpjB
  have h2 : 2 ≤ (pointMask B p).card := by
    have hlt : 1 < (pointMask B p).card := Finset.one_lt_card.mpr ⟨i,hiM,j,hjM,hij⟩
    omega
  omega

theorem privateCorePoints_card_eq_sum_private :
    (privateCorePoints B).card = ∑ i : Fin 8, (privatePointsInBlock B i).card := by
  rw [privateCorePoints_eq_biUnion]
  exact Finset.card_biUnion (pairwiseDisjoint_privatePointsInBlock B)

#print axioms privateCorePoints_card_eq_sum_private

theorem incidenceList_sum_eq_sum_incidenceAt :
    (incidenceList (pointCliqueCover B)).sum =
      ∑ i : Fin 8, incidenceAt (pointCliqueCover B) i := by
  rw [incidenceList]
  exact finRange_map_sum_eq_finset_sum fun i => incidenceAt (pointCliqueCover B) i

/-- Summed block sizes decompose into total dual incidence plus total private padding. -/
theorem sum_block_cards_eq_incidence_add_private_sum
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (∑ i : Fin 8, (B i).card) =
      (incidenceList (pointCliqueCover B)).sum +
        ∑ i : Fin 8, (privatePointsInBlock B i).card := by
  calc
    (∑ i : Fin 8, (B i).card) =
        ∑ i : Fin 8, (incidenceAt (pointCliqueCover B) i + (privatePointsInBlock B i).card) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact block_card_eq_incidence_add_private B linear i
    _ = (∑ i : Fin 8, incidenceAt (pointCliqueCover B) i) +
          ∑ i : Fin 8, (privatePointsInBlock B i).card := by
      rw [Finset.sum_add_distrib]
    _ = (incidenceList (pointCliqueCover B)).sum +
          ∑ i : Fin 8, (privatePointsInBlock B i).card := by
      rw [incidenceList_sum_eq_sum_incidenceAt]

/-- Geometric support decomposes as the number of distinct point-cliques plus total private
padding. -/
theorem corePoints_card_eq_pointCliqueCover_add_private_sum
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (corePoints B).card =
      (pointCliqueCover B).card + ∑ i : Fin 8, (privatePointsInBlock B i).card := by
  rw [corePoints_card_eq_shared_add_private B, privateCorePoints_card_eq_sum_private B,
    ← pointCliqueCover_card_eq_sharedCorePoints_card B linear]

#print axioms sum_block_cards_eq_incidence_add_private_sum
#print axioms corePoints_card_eq_pointCliqueCover_add_private_sum


/-- Support in terms of clique count, summed block sizes, and total incidence. -/
theorem corePoints_card_eq_cover_add_sizes_sub_incidence
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (corePoints B).card =
      (pointCliqueCover B).card + (∑ i : Fin 8, (B i).card) -
        (incidenceList (pointCliqueCover B)).sum := by
  have hsup := corePoints_card_eq_pointCliqueCover_add_private_sum B linear
  have hsum := sum_block_cards_eq_incidence_add_private_sum B linear
  omega

#print axioms corePoints_card_eq_cover_add_sizes_sub_incidence


/-- Extra size forced beyond the triple baseline by incidence 4/5. -/
def highExtra (x : Nat) : Nat := if x = 4 then 1 else if x = 5 then 2 else 0

theorem sum_highExtra_eq_counts (xs : List Nat) :
    (xs.map highExtra).sum = countEq xs 4 + 2 * countEq xs 5 := by
  induction xs with
  | nil => simp [countEq]
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, countEq_cons x 4 xs, countEq_cons x 5 xs]
      by_cases h4 : x = 4
      · subst x
        simp [highExtra]
        omega
      · by_cases h5 : x = 5
        · subst x
          simp [highExtra, h4]
          omega
        · have hx : highExtra x = 0 := by simp [highExtra, h4, h5]
          simp [hx, h4, h5]
          omega

#print axioms sum_highExtra_eq_counts


theorem sum_incidence_highExtra_eq_counts :
    (∑ i : Fin 8, highExtra (incidenceAt (pointCliqueCover B) i)) =
      countEq (incidenceList (pointCliqueCover B)) 4 +
        2 * countEq (incidenceList (pointCliqueCover B)) 5 := by
  rw [← finRange_map_sum_eq_finset_sum
    (fun i => highExtra (incidenceAt (pointCliqueCover B) i))]
  have hmap : (List.finRange 8).map
        (fun i => highExtra (incidenceAt (pointCliqueCover B) i)) =
      (incidenceList (pointCliqueCover B)).map highExtra := by
    rw [incidenceList, List.map_map]
    rfl
  rw [hmap, sum_highExtra_eq_counts]

/-- Each block size is at least the triple baseline plus the extra forced by incidence4/5. -/
theorem block_card_ge_baseline_extra
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) (i : Fin 8) :
    3 + highExtra (incidenceAt (pointCliqueCover B) i) ≤ (B i).card := by
  have hle : incidenceAt (pointCliqueCover B) i ≤ (B i).card := by
    rw [incidenceAt_pointCliqueCover_eq_shared_card B linear i]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have h3 : 3 ≤ (B i).card := (hsize i).1
  have hle5 : incidenceAt (pointCliqueCover B) i ≤ 5 := by
    exact hle.trans (hsize i).2
  unfold highExtra
  split_ifs <;> omega

/-- Lower bound for summed block sizes in terms of the incidence-4/5 profile. -/
theorem baseline_counts_le_sum_block_cards
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) :
    24 + countEq (incidenceList (pointCliqueCover B)) 4 +
        2 * countEq (incidenceList (pointCliqueCover B)) 5 ≤
      ∑ i : Fin 8, (B i).card := by
  calc
    24 + countEq (incidenceList (pointCliqueCover B)) 4 +
        2 * countEq (incidenceList (pointCliqueCover B)) 5 =
        ∑ i : Fin 8, (3 + highExtra (incidenceAt (pointCliqueCover B) i)) := by
      have hx := sum_incidence_highExtra_eq_counts (B := B)
      have h3sum : (∑ _i : Fin 8, 3) = 24 := by simp
      rw [Finset.sum_add_distrib]
      omega
    _ ≤ ∑ i : Fin 8, (B i).card := by
      apply Finset.sum_le_sum
      intro i hi
      exact block_card_ge_baseline_extra B linear hsize i

#print axioms baseline_counts_le_sum_block_cards




/-- Padding one block beyond its incidence-minimal size costs at least three units of excess
cost per added vertex.  This is the pointwise form used to bound support gain by cost slack. -/
theorem block_padding_cost_lower
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) (i : Fin 8) :
    3 * (B i).card + costOf (incidenceAt (pointCliqueCover B) i) ≤
      costOf (B i).card + 3 * (3 + highExtra (incidenceAt (pointCliqueCover B) i)) := by
  have hle : incidenceAt (pointCliqueCover B) i ≤ (B i).card := by
    rw [incidenceAt_pointCliqueCover_eq_shared_card B linear i]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have h3 : 3 ≤ (B i).card := (hsize i).1
  have h5 : (B i).card ≤ 5 := (hsize i).2
  have hle5 : incidenceAt (pointCliqueCover B) i ≤ 5 := hle.trans h5
  unfold costOf highExtra
  split_ifs <;> omega

/-- Summed padding cost lower bound, with sizes and baseline kept un-subtracted to avoid
natural-truncation ambiguity. -/
theorem sum_padding_cost_lower
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) :
    3 * (∑ i : Fin 8, (B i).card) + incCost (incidenceList (pointCliqueCover B)) ≤
      (∑ i : Fin 8, costOf (B i).card) +
        3 * (24 + countEq (incidenceList (pointCliqueCover B)) 4 +
          2 * countEq (incidenceList (pointCliqueCover B)) 5) := by
  have hpoint (i : Fin 8) := block_padding_cost_lower B linear hsize i
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _hi => hpoint i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hleft1 : (∑ i : Fin 8, 3 * (B i).card) = 3 * (∑ i : Fin 8, (B i).card) := by
    rw [Finset.mul_sum]
  have hleft2 : (∑ i : Fin 8, costOf (incidenceAt (pointCliqueCover B) i)) =
      incCost (incidenceList (pointCliqueCover B)) := by
    rw [incCost, incidenceList]
    have hmap : ((List.finRange 8).map fun i => incidenceAt (pointCliqueCover B) i).map costOf =
        (List.finRange 8).map fun i => costOf (incidenceAt (pointCliqueCover B) i) := by
      rw [List.map_map]
      rfl
    rw [hmap, finRange_map_sum_eq_finset_sum]
  have hright : (∑ i : Fin 8, 3 * (3 + highExtra (incidenceAt (pointCliqueCover B) i))) =
      3 * (24 + countEq (incidenceList (pointCliqueCover B)) 4 +
        2 * countEq (incidenceList (pointCliqueCover B)) 5) := by
    calc
      (∑ i : Fin 8, 3 * (3 + highExtra (incidenceAt (pointCliqueCover B) i))) =
          3 * (∑ i : Fin 8, (3 + highExtra (incidenceAt (pointCliqueCover B) i))) := by
        rw [Finset.mul_sum]
      _ = 3 * (24 + countEq (incidenceList (pointCliqueCover B)) 4 +
          2 * countEq (incidenceList (pointCliqueCover B)) 5) := by
        congr 1
        have hx := sum_incidence_highExtra_eq_counts (B := B)
        have h3sum : (∑ _i : Fin 8, 3) = 24 := by simp
        rw [Finset.sum_add_distrib]
        omega
  omega

#print axioms sum_padding_cost_lower


/-- Weakened support lower bound including the cost-slack padding capacity.  Unlike the raw
incidence-minimal support expression, this inequality is a necessary consequence of actual
support and the block-cost budget: each extra padded vertex costs at least three excess-cost
units. -/
theorem support_plus_cost_slack_lower_bound
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hcost : (∑ i : Fin 8, costOf (B i).card) ≤ 23)
    (hsupport : 12 ≤ (corePoints B).card) :
    12 ≤ (pointCliqueCover B).card +
      (24 + countEq (incidenceList (pointCliqueCover B)) 4 +
        2 * countEq (incidenceList (pointCliqueCover B)) 5) +
      (23 - incCost (incidenceList (pointCliqueCover B))) / 3 -
      (incidenceList (pointCliqueCover B)).sum := by
  let xs := incidenceList (pointCliqueCover B)
  let q := (pointCliqueCover B).card
  let x := xs.sum
  let base := 24 + countEq xs 4 + 2 * countEq xs 5
  let ci := incCost xs
  let sumB := ∑ i : Fin 8, (B i).card
  let slack := (23 - ci) / 3
  have hbase_le : base ≤ sumB := by
    dsimp [base, sumB, xs]
    exact baseline_counts_le_sum_block_cards B linear hsize
  have hxbnd : ∀ y ∈ xs, y ≤ 5 := by
    intro y hy
    dsimp [xs] at hy
    rw [incidenceList, List.mem_map] at hy
    obtain ⟨i, -, rfl⟩ := hy
    have hle : incidenceAt (pointCliqueCover B) i ≤ (B i).card := by
      rw [incidenceAt_pointCliqueCover_eq_shared_card B linear i]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    exact hle.trans (hsize i).2
  have hxlebase : x ≤ base := by
    dsimp [x, base]
    have hlen : xs.length = 8 := by simp [xs, incidenceList]
    have hb := E19Order8ArithmeticGlue.sum_le_profile_bound_expanded xs hxbnd
    omega
  have hcostpad := sum_padding_cost_lower B linear hsize
  have hcinc : 3 * sumB + ci ≤ 23 + 3 * base := by
    dsimp [sumB, ci, base, xs] at hcostpad ⊢
    omega
  have hdiffmul : 3 * (sumB - base) ≤ 23 - ci := by
    omega
  have hdiffdiv : sumB - base ≤ slack := by
    dsimp [slack]
    apply (Nat.le_div_iff_mul_le (k := 3) (x := sumB - base) (y := 23 - ci) (by decide)).mpr
    rw [Nat.mul_comm]
    exact hdiffmul
  have hsumUpper : sumB ≤ base + slack := by
    omega
  have hsupEq := corePoints_card_eq_cover_add_sizes_sub_incidence B linear
  change (corePoints B).card = q + sumB - x at hsupEq
  have hxlesumB : x ≤ sumB := le_trans hxlebase hbase_le
  have hxqsum : x ≤ q + sumB := by omega
  have hsadd : (corePoints B).card + x = q + sumB := by
    rw [hsupEq, Nat.sub_add_cancel hxqsum]
  let target := q + base + slack - x
  have hqtarget : x ≤ q + base + slack := by omega
  have htadd : target + x = q + base + slack := by
    dsimp [target]
    rw [Nat.sub_add_cancel hqtarget]
  change 12 ≤ target
  omega

#print axioms support_plus_cost_slack_lower_bound

/-- Monotonicity of the small incidence-cost step function. -/
theorem costOf_le_of_le_five {a b : Nat} (hab : a ≤ b) (hb : b ≤ 5) :
    costOf a ≤ costOf b := by
  unfold costOf
  split_ifs <;> omega

/-- The incidence-minimal cost profile is bounded pointwise by the actual block-size cost
profile. -/
theorem incCost_incidenceList_le_block_costs
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, (B i).card ≤ 5) :
    incCost (incidenceList (pointCliqueCover B)) ≤
      ∑ i : Fin 8, costOf (B i).card := by
  rw [incCost, incidenceList]
  have hmap : ((List.finRange 8).map fun i => incidenceAt (pointCliqueCover B) i).map costOf =
      (List.finRange 8).map fun i => costOf (incidenceAt (pointCliqueCover B) i) := by
    rw [List.map_map]
    rfl
  rw [hmap, finRange_map_sum_eq_finset_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hle : incidenceAt (pointCliqueCover B) i ≤ (B i).card := by
    rw [incidenceAt_pointCliqueCover_eq_shared_card B linear i]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact costOf_le_of_le_five hle (hsize i)

/-- Cost cap transfer: a geometric block-size cost budget implies the executable
incidence-minimal cost budget. -/
theorem incCost_le23_of_block_cost_budget
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, (B i).card ≤ 5)
    (hcost : (∑ i : Fin 8, costOf (B i).card) ≤ 23) :
    incCost (incidenceList (pointCliqueCover B)) ≤ 23 := by
  exact (incCost_incidenceList_le_block_costs B linear hsize).trans hcost

/-- For the large-block size range `3..5`, the step cost is exactly `choose(size,2)-1`. -/
theorem costOf_eq_pair_cost_of_size {n : Nat} (h3 : 3 ≤ n) (h5 : n ≤ 5) :
    costOf n = n * (n - 1) / 2 - 1 := by
  interval_cases n <;> decide

/-- Cost cap transfer from the standard geometric `choose(size,2)-1` budget. -/
theorem incCost_le23_of_pair_cost_budget
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hcost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23) :
    incCost (incidenceList (pointCliqueCover B)) ≤ 23 := by
  apply incCost_le23_of_block_cost_budget B linear
  · intro i
    exact (hsize i).2
  · apply le_trans _ hcost
    apply Finset.sum_le_sum
    intro i hi
    rw [costOf_eq_pair_cost_of_size (hsize i).1 (hsize i).2]


/-- Support-plus-cost-slack lower bound in the standard geometric pair-cost budget form. -/
theorem support_plus_cost_slack_lower_bound_of_pair_cost_budget
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hcost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : 12 ≤ (corePoints B).card) :
    12 ≤ (pointCliqueCover B).card +
      (24 + countEq (incidenceList (pointCliqueCover B)) 4 +
        2 * countEq (incidenceList (pointCliqueCover B)) 5) +
      (23 - incCost (incidenceList (pointCliqueCover B))) / 3 -
      (incidenceList (pointCliqueCover B)).sum := by
  have hsumeq : (∑ i : Fin 8, costOf (B i).card) =
      ∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1) := by
    apply Finset.sum_congr rfl
    intro i _
    exact costOf_eq_pair_cost_of_size (hsize i).1 (hsize i).2
  exact support_plus_cost_slack_lower_bound B linear hsize (hsumeq.trans_le hcost) hsupport

#print axioms support_plus_cost_slack_lower_bound_of_pair_cost_budget

#print axioms incCost_le23_of_pair_cost_budget
#print axioms incCost_incidenceList_le_block_costs

end E19Order8GeometricProfile
