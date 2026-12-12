import BitplaneTakeScanBridge

namespace BitplaneBatchInput

open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneTakeScanBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open BitplaneTiedScanBridge BitplaneLegalityBridge BitplaneScanSemanticBridge
open E19Atomic E19AtomicMask E19Sat

/-- Shared-plane batch input.  Vertex planes are global across the bit lanes; only the
mask representative of each lane changes.  This is the shape generated bit-sliced
certificates actually use. -/
structure BatchInput where
  width : Nat
  lineVertexPlanes : List (List Nat)
  masksAt : Fin width → List Nat
  maskConsistent : ∀ lane : Fin width, List.Forall₂ (fun lv mask => ∀ v : Fin 13,
    laneBit (lv.getD v.val 0) lane.val = mask.testBit v.val) lineVertexPlanes (masksAt lane)
  masksBounded : ∀ lane : Fin width, ∀ m ∈ masksAt lane, m < 8192
  masksNodup : ∀ lane : Fin width, (masksAt lane).Nodup

namespace BatchInput

def laneInput (B : BatchInput) (lane : Fin B.width) : LaneInput where
  lane := lane.val
  lineVertexPlanes := B.lineVertexPlanes
  masks := B.masksAt lane
  maskConsistent := B.maskConsistent lane
  masksBounded := B.masksBounded lane
  masksNodup := B.masksNodup lane

/-- Batch form of scan completeness.  The shared bitplanes are fixed; instantiation at
a lane is exactly the already-proved lane-level no-omission direction. -/
theorem takePlane_true_of_scanInsertionOK
    (B : BatchInput) (lane : Fin B.width)
    (amOf : List Nat → Nat) (baseOf : List Nat → Vec4) (mb : Vec4) (x : Finset (Fin 13))
    (pairs : List (Nat × Nat))
    (hlen : (B.laneInput lane).lines.length ≤ 15)
    (hbasecorrect : ∀ lv ∈ B.lineVertexPlanes,
      val4 (baseOf lv) lane.val =
        interCountList (B.laneInput lane).lines (laneLine lv lane.val))
    (htiedcons : ∀ lv ∈ B.lineVertexPlanes,
      tiedMaxLineConsistent (baseOf lv) mb (amOf lv) lane.val
        (laneLine lv lane.val) x.card)
    (hfull : foldOr (B.lineVertexPlanes.map amOf) = fullMask B.width)
    (hpairsSound : PairListSound pairs x)
    (hscan : ScanInsertionOK (B.laneInput lane).Fset x) :
    laneBit (takePlane (fullMask B.width) B.lineVertexPlanes pairs
        (icPlanes' B.lineVertexPlanes (vertValList x))
        (B.lineVertexPlanes.map amOf) mb) lane.val = true :=
  LaneInput.takePlane_true_of_scanInsertionOK (B.laneInput lane) lane.isLt
    amOf baseOf mb x pairs hlen hbasecorrect htiedcons hfull hpairsSound hscan

#print axioms BatchInput.takePlane_true_of_scanInsertionOK

end BatchInput
end BitplaneBatchInput
