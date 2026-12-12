set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-!
# Lightweight kernel validator for the order-eight complement census

This module deliberately avoids graph-theory and exact-cover imports.  It contains only the
bit arithmetic needed to kernel-check certificate shards.  Semantic graph reflection is done
in separate interface modules.
-/

namespace Order8ComplementScanLight

/-- Four-bit digit extraction. -/
def nib (x v : Nat) : Nat := (x >>> (4*v)) &&& 15

/-- Lexicographically ordered unordered vertex pairs. -/
def pairList28 : List (Nat × Nat) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)]

def pairAt (p : Nat) : Nat × Nat := pairList28.getD p (0,1)

/-- Low-eight-bit popcount. -/
def popcount8 (vm : Nat) : Nat :=
  (if vm.testBit 0 then 1 else 0) + (if vm.testBit 1 then 1 else 0) +
  (if vm.testBit 2 then 1 else 0) + (if vm.testBit 3 then 1 else 0) +
  (if vm.testBit 4 then 1 else 0) + (if vm.testBit 5 then 1 else 0) +
  (if vm.testBit 6 then 1 else 0) + (if vm.testBit 7 then 1 else 0)

/-- Edge positions incident with vertex index `v`. -/
def incidentEdgePos (p v : Nat) : Bool :=
  let uv := pairAt p
  uv.1 == v || uv.2 == v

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
      if vm.testBit uv.1 && vm.testBit uv.2 then
        decided.testBit p && !present.testBit p
      else true

/-- One edge position is compatible with cliqueness of `vm`. -/
def cliquePairOk (emask vm : Nat) (p : Nat) : Bool :=
  let uv := pairAt p
  if vm.testBit uv.1 && vm.testBit uv.2 then emask.testBit p else true

def cliqueMaskOk (emask vm : Nat) : Bool :=
  (List.range 28).all fun p => cliquePairOk emask vm p

/-- Executable five-clique-cover witness validator. -/
def cover5MasksOk (emask : Nat) (cms : List Nat) : Bool :=
  (cms.length == 5) &&
    (cms.all fun cm => cliqueMaskOk emask cm) &&
      (List.range 8).all fun v => cms.any fun cm => cm.testBit v

/-- Packed permutation validity: eight distinct base-16 digits below eight. -/
def permValid (perm : Nat) : Bool :=
  ((List.range 8).all fun v => decide (nib perm v < 8)) &&
    (List.range 8).all fun a =>
      (List.range 8).all fun b =>
        if a < b then nib perm a != nib perm b else true

/-- Canonical complement `C5+3K1` adjacency on canonical labels, in pure Nat form. -/
def canonicalComplementAdjNat (u v : Nat) : Bool :=
  decide (u < 5 && v < 5 && ((u+1) % 5 = v || (v+1) % 5 = u))

/-- Executable canonical-permutation isomorphism validator, lightweight version. -/
def canonicalIsoMaskOk (emask perm : Nat) : Bool :=
  permValid perm &&
    (List.range 28).all fun p =>
      let uv := pairAt p
      emask.testBit p == canonicalComplementAdjNat (nib perm uv.1) (nib perm uv.2)

/-- Certificate tree for the complement census. -/
inductive CNode where
  | invalid : CNode
  | independent (vm : Nat) : CNode
  | cover (c0 c1 c2 c3 c4 : Nat) : CNode
  | canonical (perm : Nat) : CNode
  | branch (edge : Nat) (absent present : CNode) : CNode

/-- Executable validator for complement census trees. -/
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

/-- Shallow prefix tree connecting independently validated shards. -/
inductive CPrefix where
  | terminal (node : CNode) : CPrefix
  | shard (idx : Nat) : CPrefix
  | branch (edge : Nat) (absent present : CPrefix) : CPrefix

/-- Structural validator for the shallow prefix. -/
def validCPrefix : Nat → Nat → Nat → CPrefix → Bool
  | 0, _, _, _ => false
  | fuel+1, decided, present, node =>
      match node with
      | .terminal leaf => validCNode fuel decided present leaf
      | .shard _ => true
      | .branch e absent childPresent =>
          if decide (e < 28) && !decided.testBit e then
            let d2 := decided ||| (1 <<< e)
            validCPrefix fuel d2 present absent &&
              validCPrefix fuel d2 (present ||| (1 <<< e)) childPresent
          else false

end Order8ComplementScanLight
