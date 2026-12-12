import Order8ComplementBitmaskReflection

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-!
# Format and executable validator for the order-eight critical-complement census
-/

namespace Order8ComplementBitmask

open Order8BitDFS

/-- Edge positions incident with vertex index `v`. -/
def incidentEdgePos (p v : Nat) : Bool :=
  let uv := pairAt p
  uv.1.val == v || uv.2.val == v

/-- Number of decided-present mask edges incident with vertex `v`. -/
def degreeMask (emask : Nat) (v : Nat) : Nat :=
  (List.range 28).countP fun p => emask.testBit p && incidentEdgePos p v

/-- All twenty-eight edge positions are decided. -/
def fullDecided : Nat := (1 <<< 28) - 1

/-- Independent-six scan-leaf validator using the decided mask. -/
def independent6ScanOk (decided present vm : Nat) : Bool :=
  (popcount8 vm == 6) &&
    (List.range 28).all fun p =>
      let uv := pairAt p
      if vm.testBit uv.1.val && vm.testBit uv.2.val then
        decided.testBit p && !present.testBit p
      else true

/-- Certificate tree for the complement census. -/
inductive CNode where
  | invalid : CNode
  | independent (vm : Nat) : CNode
  | cover (c0 c1 c2 c3 c4 : Nat) : CNode
  | canonical (perm : Nat) : CNode
  | branch (edge : Nat) (absent present : CNode) : CNode

/-- Executable validator for the complement census tree. -/
def validCNode : Nat → Nat → Nat → CNode → Bool
  | 0, _, _, _ => false
  | fuel+1, decided, present, node =>
      match node with
      | .invalid =>
          (List.range 8).any fun v => decide (2 < degreeMask present v)
      | .independent vm => independent6ScanOk decided present vm
      | .cover c0 c1 c2 c3 c4 => cover5MasksOk present [c0,c1,c2,c3,c4]
      | .canonical perm =>
          (decided == fullDecided) && canonicalIsoMaskOk present perm
      | .branch e absent childPresent =>
          if decide (e < 28) && !decided.testBit e then
            let d2 := decided ||| (1 <<< e)
            validCNode fuel d2 present absent &&
              validCNode fuel d2 (present ||| (1 <<< e)) childPresent
          else false


end Order8ComplementBitmask
