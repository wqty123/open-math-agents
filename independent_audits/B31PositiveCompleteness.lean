import E19m.Mod
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

open Finset E19AtomicMask

namespace B31PositiveCompleteness

def b31PositiveMasks : List Nat := [481,482,484,488,496,737,738,740,744,752,865,866,868,872,880,929,930,932,936,944,961,962,964,968,976,992,1249,1250,1252,1256,1264,1377,1378,1380,1384,1392,1441,1442,1444,1448,1456,1473,1474,1476,1480,1488,1504,1633,1634,1636,1640,1648,1697,1698,1700,1704,1712,1729,1730,1732,1736,1744,1760,1825,1826,1828,1832,1840,1857,1858,1860,1864,1872,1888,1921,1922,1924,1928,1936,1952,1984,2273,2274,2276,2280,2288,2401,2402,2404,2408,2416,2465,2466,2468,2472,2480,2497,2498,2500,2504,2512,2528,2657,2658,2660,2664,2672,2721,2722,2724,2728,2736,2753,2754,2756,2760,2768,2784,2849,2850,2852,2856,2864,2881,2882,2884,2888,2896,2912,2945,2946,2948,2952,2960,2976,3008,3169,3170,3172,3176,3184,3233,3234,3236,3240,3248,3265,3266,3268,3272,3280,3296,3361,3362,3364,3368,3376,3393,3394,3396,3400,3408,3424,3457,3458,3460,3464,3472,3488,3520,3617,3618,3620,3624,3632,3649,3650,3652,3656,3664,3680,3713,3714,3716,3720,3728,3744,3776,3841,3842,3844,3848,3856,3872,3904,3968,4321,4322,4324,4328,4336,4449,4450,4452,4456,4464,4513,4514,4516,4520,4528,4545,4546,4548,4552,4560,4576,4705,4706,4708,4712,4720,4769,4770,4772,4776,4784,4801,4802,4804,4808,4816,4832,4897,4898,4900,4904,4912,4929,4930,4932,4936,4944,4960,4993,4994,4996,5000,5008,5024,5056,5217,5218,5220,5224,5232,5281,5282,5284,5288,5296,5313,5314,5316,5320,5328,5344,5409,5410,5412,5416,5424,5441,5442,5444,5448,5456,5472,5505,5506,5508,5512,5520,5536,5568,5665,5666,5668,5672,5680,5697,5698,5700,5704,5712,5728,5761,5762,5764,5768,5776,5792,5824,5889,5890,5892,5896,5904,5920,5952,6016,6241,6242,6244,6248,6256,6305,6306,6308,6312,6320,6337,6338,6340,6344,6352,6368,6433,6434,6436,6440,6448,6465,6466,6468,6472,6480,6496,6529,6530,6532,6536,6544,6560,6592,6689,6690,6692,6696,6704,6721,6722,6724,6728,6736,6752,6785,6786,6788,6792,6800,6816,6848,6913,6914,6916,6920,6928,6944,6976,7040,7201,7202,7204,7208,7216,7233,7234,7236,7240,7248,7264,7297,7298,7300,7304,7312,7328,7360,7425,7426,7428,7432,7440,7456,7488,7552,7681,7682,7684,7688,7696,7712,7744,7808,7936]



def popcount13 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) + (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) + (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) + (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0) + (if m.testBit 8 then 1 else 0) + (if m.testBit 9 then 1 else 0) + (if m.testBit 10 then 1 else 0) + (if m.testBit 11 then 1 else 0) + (if m.testBit 12 then 1 else 0)



def positivePlaneOfMasks : List Nat → Nat
  | [] => 0
  | m :: ms => (1 <<< m) ||| positivePlaneOfMasks ms

theorem testBit_positivePlaneOfMasks_iff_mem (ms : List Nat) (lane : Nat) :
    (positivePlaneOfMasks ms).testBit lane = true ↔ lane ∈ ms := by
  induction ms with
  | nil => simp [positivePlaneOfMasks]
  | cons m ms ih =>
      simp [positivePlaneOfMasks, Nat.testBit_lor, ih]
      constructor
      · intro h
        rcases h with h | h
        · have hz : lane - m = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h.2
          have hm : lane = m := by omega
          exact Or.inl hm
        · exact Or.inr h
      · intro h
        rcases h with rfl | h
        · exact Or.inl ⟨Nat.le_refl lane, by
              have hz : lane - lane = 0 := by omega
              rw [hz]
              exact Nat.testBit_one_zero⟩
        · exact Or.inr h

def b31PositivePlane : Nat := positivePlaneOfMasks b31PositiveMasks

def b31CandidateCompletenessCheck : Bool :=
  (List.range 8192).all fun m =>
    if (popcount13 m == 5) && Nat.ble (popcount13 (m &&& 31)) 1 then
      b31PositivePlane.testBit m
    else
      true

theorem b31CandidateCompletenessCheck_true :
    b31CandidateCompletenessCheck = true := by
  decide +kernel

#print axioms b31CandidateCompletenessCheck_true


theorem popcount13_eq_card_decode13 (m : Nat) :
    popcount13 m = (decode 13 m).card := by
  unfold popcount13 decode
  rw [Finset.card_eq_sum_ite (Finset.subset_univ _)]
  rw [Fin.sum_univ_def]
  simp [List.finRange]
  omega

#print axioms popcount13_eq_card_decode13

theorem popcount13_encode (x : Finset (Fin 13)) :
    popcount13 (encode x) = x.card := by
  rw [popcount13_eq_card_decode13, decode_encode]

#print axioms popcount13_encode

theorem popcount13_encode_inter_parent31 (x : Finset (Fin 13)) :
    popcount13 ((encode x) &&& 31) = (x ∩ decode 13 31).card := by
  have h31 : encode (decode 13 31) = 31 := encode_decode (by omega)
  have henc : encode (x ∩ decode 13 31) = (encode x) &&& 31 := by
    rw [encode_inter, h31]
  rw [← henc, popcount13_encode]

#print axioms popcount13_encode_inter_parent31

theorem b31_positive_mask_mem_of_card_inter (x : Finset (Fin 13))
    (hcard : x.card = 5) (hinter : (x ∩ decode 13 31).card ≤ 1) :
    encode x ∈ b31PositiveMasks := by
  have hall : ∀ m ∈ List.range 8192,
      (if (popcount13 m == 5) && Nat.ble (popcount13 (m &&& 31)) 1 then
        b31PositivePlane.testBit m
      else
        true) = true := by
    have hc := b31CandidateCompletenessCheck_true
    unfold b31CandidateCompletenessCheck at hc
    exact (List.all_eq_true).mp hc
  have hmrange : encode x ∈ List.range 8192 := by
    rw [List.mem_range]
    exact encode_lt x
  have hb := hall (encode x) hmrange
  have hpc := popcount13_encode x
  have hpi := popcount13_encode_inter_parent31 x
  have hcond : ((popcount13 (encode x) == 5) &&
      Nat.ble (popcount13 ((encode x) &&& 31)) 1) = true := by
    rw [hpc, hpi, hcard]
    rw [Bool.and_eq_true]
    constructor
    · rw [beq_iff_eq]
    · rw [Nat.ble_eq]
      exact hinter
  simp [hcond] at hb
  exact (testBit_positivePlaneOfMasks_iff_mem b31PositiveMasks (encode x)).mp hb

#print axioms b31_positive_mask_mem_of_card_inter

end B31PositiveCompleteness
