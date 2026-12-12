import BitplaneMaskBridge
import BitplaneScanInsertionBridge

namespace BitplaneMaskLaneInput

open BitplaneLaneGeometry BitplaneMaskBridge BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

/-- Input-consistency bundle for one lane of generated vertex planes.  The plane rows
are aligned with concrete 13-bit masks; every vertex bit is required to agree. -/
structure LaneInput where
  lane : Nat
  lineVertexPlanes : List (List Nat)
  masks : List Nat
  maskConsistent : List.Forall₂ (fun lv mask => ∀ v : Fin 13,
    laneBit (lv.getD v.val 0) lane = mask.testBit v.val) lineVertexPlanes masks
  masksBounded : ∀ m ∈ masks, m < 8192
  masksNodup : masks.Nodup

namespace LaneInput

def lines (I : LaneInput) : List (Finset (Fin 13)) :=
  I.lineVertexPlanes.map fun lv => laneLine lv I.lane

def Fset (I : LaneInput) : Finset (Finset (Fin 13)) :=
  I.masks.toFinset.image (decode 13)

theorem lines_eq_decode_map (I : LaneInput) :
    I.lines = I.masks.map (decode 13) :=
  laneLines_eq_decode_map_of_forall₂ I.lineVertexPlanes I.masks I.lane I.maskConsistent

theorem lines_nodup (I : LaneInput) : I.lines.Nodup := by
  rw [lines_eq_decode_map]
  exact nodup_decode13_map_of_nodup I.masks I.masksNodup I.masksBounded

theorem lines_toFinset (I : LaneInput) : I.lines.toFinset = I.Fset := by
  rw [lines_eq_decode_map, toFinset_decode13_map]
  rfl

/-- Packaged scan-input bridge: once arithmetic/maximum witnesses and the separate
size/legality/cost/size-max facts are supplied, input consistency no longer appears as
an additional hypothesis. -/
theorem scanInsertionOK_of_scanPassPlane_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (mb : Vec4) (x : Finset (Fin 13))
    (hxnotFinset : x ∉ I.Fset)
    (hxnot : x ∉ I.lines)
    (hlen : I.lines.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hsizeMax : SizeDominates I.Fset x)
    (hmax : ∀ i : Fin I.lines.length,
      (I.lines[i]).card = x.card → interCountList I.lines I.lines[i] ≤ val4 mb I.lane)
    (hexists : ∃ i : Fin I.lines.length,
      (I.lines[i]).card = x.card ∧ interCountList I.lines I.lines[i] = val4 mb I.lane)
    (ham : ∀ lv ∈ I.lineVertexPlanes,
      (laneBit (amOf lv) I.lane = true) ↔
        (laneLine lv I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv I.lane) = val4 mb I.lane)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map amOf) mb) I.lane = true) :
    ScanInsertionOK I.Fset x :=
  scanInsertionOK_of_scanPassPlane_lane_aligned hl I.lineVertexPlanes amOf mb
    I.lines I.Fset x rfl hxnotFinset hxnot hlen I.lines_nodup I.lines_toFinset
    hsizeOk hpairLegal hcostOk hsizeMax hmax hexists ham hpass

#print axioms LaneInput.lines_eq_decode_map
#print axioms LaneInput.lines_nodup
#print axioms LaneInput.lines_toFinset
#print axioms LaneInput.scanInsertionOK_of_scanPassPlane_lane

end LaneInput
end BitplaneMaskLaneInput
