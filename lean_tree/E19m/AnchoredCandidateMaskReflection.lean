import E19m.HighcliqueCandidates
import E19m.PairBitReflection

/-!
Bit-level reflection of the proofcert candidate filter.

The executable stream enumerates 13-bit masks.  This file connects its popcount/cost/pairbit
tests to the semantic `isCandidateBlock` predicate.
-/

namespace E19AnchoredCandidateMaskReflection

open E19AtomicMask
open E19HighcliqueCandidates
open E19HighcliqueLegality
open E19SupportReachability
open E19PairBitReflection

/-- Numeric cost function used by the bitstream (`2/5/9` for sizes `3/4/5`). -/
def costOfSize (s : ℕ) : ℕ := if s = 3 then 2 else if s = 4 then 5 else 9

theorem costOfSize_eq_excessCost_of_mem_range_3_5 (A : Finset (Fin 13))
    (h3 : 3 ≤ A.card) (h5 : A.card ≤ 5) :
    costOfSize A.card = excessCost A := by
  have hcases : A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by omega
  rcases hcases with h | h | h
  · rw [costOfSize, if_pos h, excessCost, h]
    norm_num [Nat.choose]
  · rw [costOfSize, if_neg (by omega : A.card ≠ 3), if_pos h, excessCost, h]
    norm_num [Nat.choose]
  · rw [costOfSize, if_neg (by omega : A.card ≠ 3), if_neg (by omega : A.card ≠ 4), excessCost, h]
    norm_num [Nat.choose]

theorem count_decode13 (mask : ℕ) (hmask : mask < 2^13) :
    count mask = (decode 13 mask).card := by
  rw [← count_encode (decode 13 mask), encode_decode hmask]

/-- Exact executable candidate predicate after decoding a 13-bit mask.  The final atom is the
bitmask form of pair-disjointness. -/
def executableCandidateTest (core : Finset (Finset (Fin 13))) (mask : ℕ) : Prop :=
  3 ≤ count mask ∧ count mask ≤ 5 ∧
    familyCost core + costOfSize (count mask) ≤ 23 ∧
    (pairBitMask (decode 13 mask) &&& coveredPairBitMask core) = 0

/-- The executable 13-bit candidate filter is exactly the semantic candidate-block predicate. -/
theorem executableCandidateTest_iff_isCandidateBlock
    (core : Finset (Finset (Fin 13))) (mask : ℕ) (hmask : mask < 2^13) :
    executableCandidateTest core mask ↔ isCandidateBlock core (decode 13 mask) := by
  have hcard : count mask = (decode 13 mask).card := count_decode13 mask hmask
  constructor
  · intro h
    obtain ⟨h3,h5,hcost,hpair⟩ := h
    refine ⟨?_,?_,?_,?_⟩
    · rwa [hcard] at h3
    · rwa [hcard] at h5
    · intro U hU
      exact (pairBitMask_disjoint_zero_iff_linear core (decode 13 mask)).mp hpair U hU
    · have hcosteq : costOfSize (count mask) = excessCost (decode 13 mask) := by
        rw [hcard]
        exact costOfSize_eq_excessCost_of_mem_range_3_5 _ (by rwa [hcard] at h3)
          (by rwa [hcard] at h5)
      dsimp [initialCostFeasible]
      rwa [hcosteq] at hcost
  · intro h
    obtain ⟨h3,h5,hcompat,hcost⟩ := h
    refine ⟨?_,?_,?_,?_⟩
    · rwa [hcard]
    · rwa [hcard]
    · have hcosteq : costOfSize (count mask) = excessCost (decode 13 mask) := by
        rw [hcard]
        exact costOfSize_eq_excessCost_of_mem_range_3_5 _ h3 h5
      rw [hcosteq]
      exact hcost
    · exact (pairBitMask_disjoint_zero_iff_linear core (decode 13 mask)).mpr hcompat

#print axioms executableCandidateTest_iff_isCandidateBlock

end E19AnchoredCandidateMaskReflection
