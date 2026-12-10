import SplitCertificateCompute

/-!
# Computational checker for exact-five pair certificates

Vertices are bit positions `0,...,12`.  A certificate consists of the large-block masks, one
five-palette color for each large block in input order, and one thirteen-palette color for every
uncovered pair line in deterministic order.  Mixed constraints are simple intersection constraints:
an intersecting large/pair pair must receive different embedded colors.
-/

namespace ExactFivePairCert

open SplitCert

/-- Uncovered pair lines of a large-block family in deterministic order. -/
def pairLines (blocks : List Nat) : List Nat :=
  (pairMasks 13).filter (fits blocks)

/-- Pair-endpoint/large-block mixed avoidance.  Since large blocks use the embedded five-palette
colors numerically as `0,...,4`, color equality can be compared directly. -/
def mixedOK (largePairs pairPairs : List (Nat × Nat)) : Bool :=
  pairPairs.all fun p =>
    largePairs.all fun b =>
      decide ((p.1 &&& b.1) = 0) || decide (p.2 ≠ b.2)

/-- Computational exact-five pair certificate checker. -/
def exactFivePairCertificateOK (blocks largeColors pairColors : List Nat) : Bool :=
  let lp := pairLines blocks
  decide (largeColors.length = blocks.length) &&
  decide (pairColors.length = lp.length) &&
  largeBlocksOK 13 blocks &&
  (largeColors.all fun c => decide (c < 5)) &&
  (pairColors.all fun c => decide (c < 13)) &&
  properColoring 5 (blocks.zip largeColors) &&
  properColoring 13 (lp.zip pairColors) &&
  mixedOK (blocks.zip largeColors) (lp.zip pairColors)

end ExactFivePairCert
