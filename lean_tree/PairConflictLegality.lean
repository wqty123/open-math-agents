import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card

namespace PairConflictLegality

variable {V : Type} [DecidableEq V]

/-- A candidate line `C` has a pair conflict with an existing family when two distinct
candidate vertices already occur together in one existing line. -/
def PairConflict (F : List (Finset V)) (C : Finset V) : Prop :=
  ∃ m ∈ F, ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ u ∈ m ∧ v ∈ m

/-- Pair-conflict absence is exactly the linear-family legality condition that every
existing line meets the candidate in at most one vertex. -/
theorem pairConflict_iff_exists_intersection_card_lt
    (F : List (Finset V)) (C : Finset V) :
    PairConflict F C ↔ ∃ m ∈ F, 1 < (C ∩ m).card := by
  constructor
  · rintro ⟨m, hmF, u, huC, v, hvC, huv, hum, hvm⟩
    refine ⟨m, hmF, ?_⟩
    rw [Finset.one_lt_card]
    refine ⟨u, ?_, v, ?_, huv⟩
    · rw [Finset.mem_inter]
      exact ⟨huC, hum⟩
    · rw [Finset.mem_inter]
      exact ⟨hvC, hvm⟩
  · rintro ⟨m, hmF, hcard⟩
    rw [Finset.one_lt_card] at hcard
    rcases hcard with ⟨u, hu, v, hv, huv⟩
    rw [Finset.mem_inter] at hu hv
    exact ⟨m, hmF, u, hu.1, v, hv.1, huv, hu.2, hv.2⟩

theorem not_pairConflict_iff_intersections_at_most_one
    (F : List (Finset V)) (C : Finset V) :
    ¬ PairConflict F C ↔ ∀ m ∈ F, (C ∩ m).card ≤ 1 := by
  rw [pairConflict_iff_exists_intersection_card_lt]
  constructor
  · intro h m hm
    by_contra hle
    have hgt : 1 < (C ∩ m).card := by omega
    exact h ⟨m, hm, hgt⟩
  · intro h hex
    rcases hex with ⟨m, hm, hgt⟩
    have hle := h m hm
    omega

#print axioms pairConflict_iff_exists_intersection_card_lt
#print axioms not_pairConflict_iff_intersections_at_most_one

end PairConflictLegality
