import BitplaneCounterPlanes
import BitplaneBucket31Semantic
import B31PositiveCompleteness

namespace B31PlaneCompletenessTest

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality BitplaneLaneGeometry BitplaneScanLogic
open BitplaneBucket31Compute BitplaneBucket31Semantic BitplaneCounterPlanes
open B31PositiveCompleteness E19AtomicMask L3Bucket31Coverage

def b31CounterPlanes : List Nat :=
  (List.range 13).map fun v => counterPlane 13 v

theorem getD_b31CounterPlanes (v : Nat) (hv : v < 13) :
    b31CounterPlanes.getD v 0 = counterPlane 13 v := by
  simp [b31CounterPlanes, List.getD_map, hv]

theorem extractMask13_b31CounterPlanes_eq_lane (lane : Nat) (hl : lane < 8192) :
    extractMask13 b31CounterPlanes lane = lane := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 13
  · change laneBit (extractMask13 b31CounterPlanes lane) j = lane.testBit j
    rw [laneBit_extractMask13 b31CounterPlanes lane j hj]
    rw [getD_b31CounterPlanes j hj]
    exact laneBit_counterPlane_eq_testBit 13 j lane hj hl
  · have hjge : 13 ≤ j := Nat.le_of_not_lt hj
    have h13 : lane < 2^13 := by
      norm_num at hl ⊢
      exact hl
    have hsmall : lane < 2^j :=
      lt_of_lt_of_le h13 (Nat.pow_le_pow_right (by decide : 0 < 2) hjge)
    rw [extractMask13_high_testBit_false b31CounterPlanes lane j hjge,
      Nat.testBit_lt_two_pow hsmall]

theorem laneLine_b31CounterPlanes_eq_decode (lane : Nat) (hl : lane < 8192) :
    laneLine b31CounterPlanes lane = decode 13 lane := by
  calc
    laneLine b31CounterPlanes lane = decode 13 (extractMask13 b31CounterPlanes lane) :=
      laneLine_eq_decode_extractMask13 b31CounterPlanes lane
    _ = decode 13 lane := by rw [extractMask13_b31CounterPlanes_eq_lane lane hl]

def b31PositiveCoveragePlane : Nat :=
  b31CandidateScanPlane 8192 b31CounterPlanes &&&
    bn (fullMask 8192) b31PositivePlane

theorem b31PositiveCoveragePlane_zero :
    b31PositiveCoveragePlane = 0 := by
  decide +kernel

theorem b31PositivePlane_bit_of_scan_lane {lane : Nat} (hl : lane < 8192)
    (hscan : laneBit (b31CandidateScanPlane 8192 b31CounterPlanes) lane = true) :
    b31PositivePlane.testBit lane = true := by
  have hf : laneBit (fullMask 8192) lane = true := laneBit_fullMask hl
  have hzbit : laneBit b31PositiveCoveragePlane lane = false :=
    laneBit_false_of_eq_zero _ lane b31PositiveCoveragePlane_zero
  unfold b31PositiveCoveragePlane at hzbit
  rw [laneBit_land] at hzbit
  cases hp : b31PositivePlane.testBit lane
  · have hbn : laneBit (bn (fullMask 8192) b31PositivePlane) lane = true := by
      rw [laneBit_bn hf]
      simp [laneBit, hp]
    rw [hscan, hbn] at hzbit
    contradiction
  · rfl

theorem b31_positive_mask_mem_of_card_inter_plane (x : Finset (Fin 13))
    (hcard : x.card = 5) (hinter : (x ∩ decode 13 31).card ≤ 1) :
    encode x ∈ b31PositiveMasks := by
  let m := encode x
  have hm : m < 8192 := by
    change encode x < 8192
    exact encode_lt x
  have hline31 : bucket31Line = decode 13 31 := by
    decide +kernel
  have hinterB : (x ∩ bucket31Line).card ≤ 1 := by
    rw [hline31]
    exact hinter
  have hlane : laneLine b31CounterPlanes m = x := by
    change laneLine b31CounterPlanes m = x
    rw [laneLine_b31CounterPlanes_eq_decode m hm]
    exact decode_encode x
  have hcardlane : (laneLine b31CounterPlanes m).card = 5 := by
    rw [hlane]
    exact hcard
  have hinterlane : ((laneLine b31CounterPlanes m) ∩ bucket31Line).card ≤ 1 := by
    rw [hlane]
    exact hinterB
  have hscan := b31CandidateScanPlane_lane_of_card5_inter hm b31CounterPlanes hcardlane hinterlane
  have hbit := b31PositivePlane_bit_of_scan_lane hm hscan
  change encode x ∈ b31PositiveMasks
  exact (testBit_positivePlaneOfMasks_iff_mem b31PositiveMasks (encode x)).mp hbit

#print axioms b31PositiveCoveragePlane_zero
#print axioms b31_positive_mask_mem_of_card_inter_plane


end B31PlaneCompletenessTest
