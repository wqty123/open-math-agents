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

/-- Little-endian fixed-width packing of small natural numbers. -/
def packFixed (width : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + (1 <<< width) * packFixed width xs

/-- Little-endian fixed-width unpacking. -/
def unpackFixed (width count packed : Nat) : List Nat :=
  (List.range count).map fun i => (packed >>> (width * i)) % (1 <<< width)

/-- Packed exact-five certificate: large colors use 3 bits each and pair colors 4 bits each,
in the same deterministic orders as `exactFiveCertificateOK`. -/
def exactFivePackedCertificateOK
    (n : Nat) (blocks : List Nat) (packedLarge packedPair : Nat) : Bool :=
  let ps := pairLines n blocks
  exactFiveCertificateOK n blocks
    (unpackFixed 3 blocks.length packedLarge)
    (unpackFixed 4 ps.length packedPair)


end ExactFiveCert
