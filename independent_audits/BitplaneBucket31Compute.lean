import BitplaneLaneVaryingPerm
import BitplaneCardinality

namespace BitplaneBucket31Compute

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality
open BitplaneScanLogic BitplaneLaneVaryingPerm BitplaneFamilySetEquality

def constVertexPlanes (width mask : Nat) : List Nat :=
  (List.range 13).map fun v => if mask.testBit v then fullMask width else 0

def b31ParentPlanes (width : Nat) : List Nat := constVertexPlanes width 31

def selectPlane (full sel yes no : Nat) : Nat :=
  (sel &&& yes) ||| ((bn full sel) &&& no)

def selectVertexPlanes (full sel : Nat) (yes no : List Nat) : List Nat :=
  (List.range 13).map fun v =>
    selectPlane full sel (yes.getD v 0) (no.getD v 0)

def b31TargetPlanes (width sel : Nat) : List (List Nat) :=
  let full := fullMask width
  let rowA1 := constVertexPlanes width 31
  let rowA2 := constVertexPlanes width 481
  let rowB1 := constVertexPlanes width 31
  let rowB2 := constVertexPlanes width 992
  [selectVertexPlanes full sel rowB1 rowA1,
   selectVertexPlanes full sel rowB2 rowA2]

def icPlaneVar (lv cv : List Nat) : Nat :=
  foldOr ((List.range 13).map fun v => (lv.getD v 0) &&& (cv.getD v 0))

def le1Plane (full width : Nat) (x : Vec4) : Nat :=
  bn full (gt4 full x (constVec4 width 1))

def b31CandidateScanPlane (width : Nat) (cv : List Nat) : Nat :=
  let full := fullMask width
  let sizeOK := eq4 full (cardVecOfPlanes cv) (constVec4 width 5)
  let ic := icPlaneVar (b31ParentPlanes width) cv
  let interOK := le1Plane full width (count4 [ic])
  sizeOK &&& interOK

def b31PlaneCheck (width active : Nat) (cv : List Nat) (pdigs : List (List Nat)) (childB : Nat) : Nat :=
  let full := fullMask width
  let queryRows := [b31ParentPlanes width, cv]
  let muxed := muxRowsPlanes full queryRows pdigs
  let target := b31TargetPlanes width childB
  b31CandidateScanPlane width cv &&&
    permValidPlane full pdigs &&&
    familySetEqPlane full muxed target &&&
    active

end BitplaneBucket31Compute
