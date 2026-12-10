import SplitCertificateCompute

/-!
Pure computational checker for exact-five large/pair coloring certificates.

The input is the list of large-block masks.  Pair lines are exactly the uncovered pairs in
`SplitCert.pairMasks` order.  Large colors are `0,...,4`; pair colors are `0,...,12`.
-/

namespace ExactFiveCert

open SplitCert

def pairLines (n : Nat) (blocks : List Nat) : List Nat :=
  (pairMasks n).filter (fits blocks)

/-- Properness within one indexed color class family. -/
def properColoredMasks (lines : List (Nat × Nat)) : Bool :=
  lines.all fun x => lines.all fun y =>
    decide (x.1 = y.1) || decide (x.2 ≠ y.2) || decide ((x.1 &&& y.1) = 0)

/-- Mixed avoidance: a pair-line color may not equal the embedded large color of any large
block incident with either endpoint. -/
def mixedAvoidance (blocks largeColors : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  pairs.all fun pc =>
    (blocks.zip largeColors).all fun bc =>
      decide ((pc.1 &&& bc.1) = 0) || decide (pc.2 ≠ bc.2)

/-- Kernel-checkable exact-five certificate. -/
def exactFiveCertificateOK (n : Nat) (blocks largeColors pairColors : List Nat) : Bool :=
  let ps := pairLines n blocks
  decide (largeColors.length = blocks.length) &&
  decide (pairColors.length = ps.length) &&
  (largeColors.all fun c => decide (c < 5)) &&
  (pairColors.all fun c => decide (c < 13)) &&
  largeBlocksOK n blocks &&
  properColoredMasks (blocks.zip largeColors) &&
  properColoredMasks (ps.zip pairColors) &&
  mixedAvoidance blocks largeColors (ps.zip pairColors)

end ExactFiveCert
