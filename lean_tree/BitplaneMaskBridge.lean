import BitplaneLaneGeometry
import E19m.Sat
import Mathlib.Tactic.NormNum

namespace BitplaneMaskBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4
open E19Atomic E19AtomicMask E19Sat

/-- If every vertex plane agrees bitwise with a 13-bit mask at a lane, the lane line is
exactly the decoded mask.  This is the input-consistency bridge generated bitplane
certificates must supply. -/
theorem laneLine_eq_decode_of_bitwise
    (lv : List Nat) (lane mask : Nat)
    (hmask : ∀ v : Fin 13,
      laneBit (lv.getD v.val 0) lane = mask.testBit v.val) :
    laneLine lv lane = decode 13 mask := by
  ext v
  rw [mem_laneLine]
  simp [decode]
  exact hmask v

/-- A cardinality consequence of mask input consistency. -/
theorem laneLine_card_eq_popc_of_bitwise
    (lv : List Nat) (lane mask : Nat)
    (hmask : ∀ v : Fin 13,
      laneBit (lv.getD v.val 0) lane = mask.testBit v.val) :
    (laneLine lv lane).card = popc mask := by
  rw [laneLine_eq_decode_of_bitwise lv lane mask hmask, card_decode]

/-- Pointwise mask consistency lifts a whole row of vertex planes to the corresponding
list of decoded masks. -/
theorem laneLines_eq_decode_map_of_forall₂
    (lineVertexPlanes : List (List Nat)) (masks : List Nat) (lane : Nat)
    (hmask : List.Forall₂ (fun lv mask => ∀ v : Fin 13,
      laneBit (lv.getD v.val 0) lane = mask.testBit v.val) lineVertexPlanes masks) :
    (lineVertexPlanes.map fun lv => laneLine lv lane) = masks.map (decode 13) := by
  induction hmask with
  | nil => rfl
  | cons hvh htail ih =>
      simp [laneLine_eq_decode_of_bitwise _ _ _ hvh, ih]

theorem decode13_injective_of_lt8192 {a b : Nat} (ha : a < 8192) (hb : b < 8192)
    (h : decode 13 a = decode 13 b) : a = b := by
  have henc := congrArg encode h
  have ha' : a < 2 ^ 13 := by norm_num at ha ⊢; exact ha
  have hb' : b < 2 ^ 13 := by norm_num at hb ⊢; exact hb
  rw [encode_decode ha', encode_decode hb'] at henc
  exact henc

theorem nodup_decode13_map_of_nodup (masks : List Nat) (hnd : masks.Nodup)
    (hb : ∀ m ∈ masks, m < 8192) :
    (masks.map (decode 13)).Nodup := by
  apply (List.nodup_map_iff_inj_on hnd).mpr
  intro x hx y hy hxy
  exact decode13_injective_of_lt8192 (hb x hx) (hb y hy) hxy

theorem toFinset_decode13_map (masks : List Nat) :
    (masks.map (decode 13)).toFinset = masks.toFinset.image (decode 13) := by
  ext x
  simp

#print axioms decode13_injective_of_lt8192
#print axioms nodup_decode13_map_of_nodup
#print axioms toFinset_decode13_map

#print axioms laneLines_eq_decode_map_of_forall₂

#print axioms laneLine_eq_decode_of_bitwise
#print axioms laneLine_card_eq_popc_of_bitwise

end BitplaneMaskBridge
