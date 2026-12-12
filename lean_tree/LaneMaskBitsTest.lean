import BitplaneFixedColoringReflection

namespace BitplaneFixedColoringReflection

open BitplaneCount4 E19Split E19AtomicMask

theorem decode13_scatterBitPlane_eq_laneLineC (lv : List Nat) (lane : Nat)
    (hlv : lv.length = 13) :
    decode 13 (scatterBitPlane lv lane) = laneLineC lv lane := by
  ext v
  simp [decode, mem_laneLineC]
  have hv0 : v.val < 13 := v.isLt
  have hv : v.val < lv.length := by omega
  change laneBit (scatterBitPlane lv lane) v.val = _
  rw [laneBit_scatterBitPlane hv]
  rw [getN_eq_listGetD]
  rfl

theorem foldOrB_lt_two_pow (xs : List Nat) (n : Nat)
    (h : ∀ x ∈ xs, x < 2 ^ n) : foldOrB xs < 2 ^ n := by
  induction xs with
  | nil => simp [foldOrB]
  | cons x xs ih =>
      simp [foldOrB]
      exact Nat.or_lt_two_pow (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem scatterBitPlane13_lt (lv : List Nat) (lane : Nat)
    (hlv : lv.length = 13) : scatterBitPlane lv lane < 8192 := by
  unfold scatterBitPlane
  rw [hlv]
  apply foldOrB_lt_two_pow _ 13
  intro x hx
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  by_cases hb : ((lv[v]?).getD 0).testBit lane = true
  · rw [if_pos hb]
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hv)
  · rw [if_neg hb]
    exact (by decide : 0 < 8192)

theorem scatterBitPlane_eq_encode_laneLineC (lv : List Nat) (lane : Nat)
    (hlv : lv.length = 13) :
    scatterBitPlane lv lane = encode (laneLineC lv lane) := by
  rw [← decode13_scatterBitPlane_eq_laneLineC lv lane hlv]
  exact (encode_decode (scatterBitPlane13_lt lv lane hlv)).symm

theorem scatterLaneMasks_eq_laneMasksOfPlanes (rows : List (List Nat)) (lane : Nat)
    (hlen : ∀ lv ∈ rows, lv.length = 13) :
    (rows.map fun lv => scatterBitPlane lv lane) = laneMasksOfPlanes rows lane := by
  induction rows with
  | nil => simp [laneMasksOfPlanes]
  | cons lv rows ih =>
      have hh := scatterBitPlane_eq_encode_laneLineC lv lane (hlen lv (by simp))
      have ht := ih (fun x hx => hlen x (by simp [hx]))
      simp [laneMasksOfPlanes, hh, ht]

#print axioms scatterBitPlane_eq_encode_laneLineC
#print axioms scatterLaneMasks_eq_laneMasksOfPlanes

end BitplaneFixedColoringReflection
