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

def minPos1 (n m : Nat) : Nat := (positions1 n m).foldl min (n + 1)
def maxPos1 (n m : Nat) : Nat := (positions1 n m).foldl max 0

/-- Pointwise Hindman splitness of a nonempty line, with vertices encoded as `1,...,n`. -/
def splitMask (n m c : Nat) : Bool :=
  decide (maxPos1 n m ≤ c) || decide (c < minPos1 n m)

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
  colors.all fun c => decide (c < ncolors) &&
  largeBlocksOK n blocks &&
  properColoring ncolors (lines.zip colors) &&
  (lines.zip colors).all fun mc => splitMask n mc.1 mc.2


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

end SplitCert
