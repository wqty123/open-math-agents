/-!
Pure computational checker for Hindman split-coloring certificates.

Vertices are bit positions `0,...,n-1`, interpreted as positive Hindman positions
`1,...,n`.  A certificate gives only the large-block masks and one color for every
line of their completion in deterministic order: large blocks first, then uncovered
pair lines in lexicographic order.
-/

namespace SplitCert

def clear (m : Nat) : Nat := m &&& (m - 1)

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all fun u => clear (b &&& u) == 0

def pairMasks (n : Nat) : List Nat :=
  (List.range n).flatMap fun j =>
    (List.range j).map fun i => (1 <<< i) ||| (1 <<< j)

/-- Completion lines in deterministic certificate order. -/
def completionLines (n : Nat) (blocks : List Nat) : List Nat :=
  blocks ++ (pairMasks n).filter (fits blocks)

def positions1 (n m : Nat) : List Nat :=
  ((List.range n).filter fun i => m.testBit i).map (· + 1)

/-- Pointwise Hindman splitness, with vertices encoded as positive positions `1,...,n`. -/
def splitMask (n m c : Nat) : Bool :=
  ((positions1 n m).all fun x => decide (x ≤ c)) ||
    ((positions1 n m).all fun x => decide (c < x))

/-- Properness: distinct intersecting lines must receive distinct colors.  The quadratic
check is retained because it has a simple soundness proof and is still small for n=12/13
terminal rows. -/
def properColoring (_ncolors : Nat) (lines : List (Nat × Nat)) : Bool :=
  lines.all fun x => lines.all fun y =>
    decide (x.1 = y.1) || decide (x.2 ≠ y.2) || decide ((x.1 &&& y.1) = 0)

/-- Validate the large-block input: masks are in range, have size 3–5, and are pairwise linear. -/
def largeBlocksOK (n : Nat) (blocks : List Nat) : Bool :=
  decide blocks.Nodup &&
  blocks.all (fun b => decide (b < 2 ^ n) && decide (3 ≤ (positions1 n b).length) && decide ((positions1 n b).length ≤ 5)) &&
  blocks.all fun a => blocks.all fun b =>
    decide (a = b) || decide ((positions1 n (a &&& b)).length ≤ 1)

/-- A split certificate is proper, covers the completion exactly once, uses the stated
palette, and every line is pointwise Low/High for its assigned color. -/
def splitCertificateOK (n ncolors : Nat) (blocks colors : List Nat) : Bool :=
  let lines := completionLines n blocks
  decide (colors.length = lines.length) &&
  decide lines.Nodup &&
  (lines.all fun m => decide (m < 2 ^ n)) &&
  (colors.all fun c => decide (c < ncolors)) &&
  largeBlocksOK n blocks &&
  properColoring ncolors (lines.zip colors) &&
  ((lines.zip colors).all fun mc => splitMask n mc.1 mc.2)


/-- Color assigned to a line in deterministic order, if present. -/
def colorAtLine (lines colors : List Nat) (line : Nat) : Option Nat :=
  match (lines.zip colors).find? (fun mc => mc.1 = line) with
  | none => none
  | some mc => some mc.2

/-- Additional side condition used by enlarged-line Hindman extension: a distinguished
residual large line has color zero. -/
def splitCertificateDistinguishedOK (n ncolors : Nat) (blocks colors : List Nat) (distinguished : Nat) : Bool :=
  splitCertificateOK n ncolors blocks colors &&
  decide (distinguished ∈ completionLines n blocks) &&
  decide (colorAtLine (completionLines n blocks) colors distinguished = some 0)

/-- Union bit mask of a list of block masks. -/
def unionMask (blocks : List Nat) : Nat := blocks.foldr (· ||| ·) 0

/-- Bit mask of a vertex list. -/
def maskOfList (xs : List Nat) : Nat := xs.foldr (fun x acc => acc ||| (1 <<< x)) 0

/-- Relabel target vertices into certificate positions.  `order[k]` is the target vertex
at positive Hindman position `k+1`; certificate bit `k` encodes that position. -/
def relabelMaskByOrder (order : List Nat) (b : Nat) : Nat :=
  (List.range 13).foldl
    (fun acc v => if b.testBit v then acc ||| (1 <<< order.idxOf v) else acc) 0

/-- A twelve-vertex Hindman order on the thirteen target vertices. -/
def orderOK (order : List Nat) : Bool :=
  decide (order.length = 12) && decide order.Nodup && (order.all fun v => decide (v < 13))

/-- Row identity for support-twelve certificates: the target large support is exactly the
ordered twelve vertices, and relabeling every target large block yields exactly the certified
large-block list in the same order. -/
def rowIdentityOK (order targetBlocks certBlocks : List Nat) : Bool :=
  orderOK order &&
  decide (unionMask targetBlocks = maskOfList order) &&
  decide (targetBlocks.map (relabelMaskByOrder order) = certBlocks)

/-- Full support-twelve split certificate with row identity. -/
def splitRowCertificateOK (order targetBlocks certBlocks colors : List Nat) : Bool :=
  rowIdentityOK order targetBlocks certBlocks &&
  splitCertificateOK 12 12 certBlocks colors

/-- Support-thirteen r1 variant: in addition, a distinguished residual line has color zero. -/
def splitRowCertificateDistinguishedOK
    (order targetBlocks certBlocks colors : List Nat) (distinguished : Nat) : Bool :=
  rowIdentityOK order targetBlocks certBlocks &&
  splitCertificateDistinguishedOK 12 12 certBlocks colors distinguished


/-- Little-endian fixed-width packing of small natural numbers. -/
def packFixed (width : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + (1 <<< width) * packFixed width xs

/-- Little-endian fixed-width unpacking. -/
def unpackFixed (width count packed : Nat) : List Nat :=
  (List.range count).map fun i => (packed >>> (width * i)) % (1 <<< width)

/-- Packed split certificate colors: four bits per completion line in deterministic order. -/
def splitPackedRowCertificateOK
    (order targetBlocks certBlocks : List Nat) (packedColors : Nat) : Bool :=
  let count := (completionLines 12 certBlocks).length
  splitRowCertificateOK order targetBlocks certBlocks (unpackFixed 4 count packedColors)

/-- Packed distinguished split certificate. -/
def splitPackedRowCertificateDistinguishedOK
    (order targetBlocks certBlocks : List Nat) (packedColors distinguished : Nat) : Bool :=
  let count := (completionLines 12 certBlocks).length
  splitRowCertificateDistinguishedOK order targetBlocks certBlocks
    (unpackFixed 4 count packedColors) distinguished


end SplitCert
