import BitplaneCount4
import B31PositiveCompleteness

namespace B31PositivePlaneTest

open BitplaneCount4 B31PositiveCompleteness E19AtomicMask

def positivePlaneOfMasks : List Nat → Nat
  | [] => 0
  | m :: ms => (1 <<< m) ||| positivePlaneOfMasks ms

theorem laneBit_one_shiftLeft (lane k : Nat) :
    laneBit (1 <<< k) lane = decide (k = lane) := by
  rw [Nat.one_shiftLeft]
  simp [laneBit, Nat.testBit_two_pow, eq_comm]

theorem laneBit_positivePlaneOfMasks_iff_mem (ms : List Nat) (lane : Nat) :
    laneBit (positivePlaneOfMasks ms) lane = true ↔ lane ∈ ms := by
  induction ms with
  | nil => simp [positivePlaneOfMasks, laneBit]
  | cons m ms ih =>
      simp [positivePlaneOfMasks, laneBit_lor, laneBit_one_shiftLeft, ih]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      · intro h
        rcases h with rfl | h
        · exact Or.inl (by simp)
        · exact Or.inr h

def b31PositivePlane : Nat := positivePlaneOfMasks b31PositiveMasks

def b31CandidateCompletenessPlaneCheck : Bool :=
  (List.range 8192).all fun m =>
    if (popcount13 m == 5) && Nat.ble (popcount13 (m &&& 31)) 1 then
      laneBit b31PositivePlane m
    else
      true

theorem b31CandidateCompletenessPlaneCheck_true :
    b31CandidateCompletenessPlaneCheck = true := by
  decide +kernel

end B31PositivePlaneTest
