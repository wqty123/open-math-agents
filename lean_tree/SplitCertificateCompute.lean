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

/-- Properness: within each color class, distinct lines must be vertex-disjoint.  Grouping
by color keeps kernel checking near-linear in the number of colors while retaining a simple
soundness proof. -/
def properColoring (ncolors : Nat) (lines : List (Nat × Nat)) : Bool :=
  (List.range ncolors).all fun c =>
    let group := lines.filter fun mc => mc.2 = c
    group.all fun x => group.all fun y =>
      decide (x.1 = y.1) || decide ((x.1 &&& y.1) = 0)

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


/-- Computational version of Hindman's color shift for a line. -/
def shiftColorMask (n c : Nat) : Bool → Nat
  | true => c
  | false => if c = 0 then n else c - 1

/-- Whether the shifted distinguished-line color avoids every outside-star color `x-1`.
This is the computational form of the weakened enlarged-line side condition. -/
def shiftFreeMask (n m c : Nat) : Bool :=
  let low := (positions1 n m).all fun x => decide (x ≤ c)
  let shifted := shiftColorMask n c low
  (List.range n).all fun i =>
    decide (m.testBit i) || decide (shifted ≠ i)

/-- Split certificate with the weakened distinguished-line side condition. -/
def splitCertificateShiftFreeDistinguishedOK
    (n ncolors : Nat) (blocks colors : List Nat) (distinguished : Nat) : Bool :=
  splitCertificateOK n ncolors blocks colors &&
  decide (distinguished ∈ completionLines n blocks) &&
  (match colorAtLine (completionLines n blocks) colors distinguished with
   | none => false
   | some c => shiftFreeMask n distinguished c)

/-- Row-linked version of the weakened distinguished certificate. -/
def splitRowCertificateShiftFreeDistinguishedOK
    (order targetBlocks certBlocks colors : List Nat) (distinguished : Nat) : Bool :=
  rowIdentityOK order targetBlocks certBlocks &&
  splitCertificateShiftFreeDistinguishedOK 12 12 certBlocks colors distinguished

/-- Packed row-linked version of the weakened distinguished certificate. -/
def splitPackedRowCertificateShiftFreeDistinguishedOK
    (order targetBlocks certBlocks : List Nat) (packedColors distinguished : Nat) : Bool :=
  let count := (completionLines 12 certBlocks).length
  splitRowCertificateShiftFreeDistinguishedOK order targetBlocks certBlocks
    (unpackFixed 4 count packedColors) distinguished


/-- Fast properness checker using sixteen-bit vertex-mask segments per color.  This is
computationally linear in the number of lines; the grouped quadratic checker remains the
simple semantic reference. -/
def properColoringFastGo : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (m, c) :: xs, acc =>
    let sh := 16 * c
    let seg := (acc >>> sh) % 65536
    ((seg &&& m) == 0) && properColoringFastGo xs (acc + (m <<< sh))

def properColoringFast (_ncolors : Nat) (lines : List (Nat × Nat)) : Bool :=
  properColoringFastGo lines 0

/-- Fast variant of the split certificate checker. -/
def splitCertificateFastOK (n ncolors : Nat) (blocks colors : List Nat) : Bool :=
  let lines := completionLines n blocks
  decide (colors.length = lines.length) &&
  decide lines.Nodup &&
  (lines.all fun m => decide (m < 2 ^ n)) &&
  (colors.all fun c => decide (c < ncolors)) &&
  largeBlocksOK n blocks &&
  properColoringFast ncolors (lines.zip colors) &&
  ((lines.zip colors).all fun mc => splitMask n mc.1 mc.2)

/-- Fast packed row variant. -/
def splitPackedRowCertificateFastOK
    (order targetBlocks certBlocks : List Nat) (packedColors : Nat) : Bool :=
  let count := (completionLines 12 certBlocks).length
  rowIdentityOK order targetBlocks certBlocks &&
  splitCertificateFastOK 12 12 certBlocks (unpackFixed 4 count packedColors)


/-- A full permutation of the thirteen target vertices, mapping each target vertex to a
certificate bit position.  Position `12` is reserved for the deleted/new-point coordinate. -/
def permListOK13 (perm : List Nat) : Bool :=
  decide (perm.length = 13) && decide perm.Nodup && (perm.all fun v => decide (v < 13))

/-- Relabel a target mask by a full vertex permutation. -/
def relabelMaskByPerm (perm : List Nat) (b : Nat) : Nat :=
  (List.range 13).foldl
    (fun acc v => if b.testBit v then acc ||| (1 <<< perm[v]!) else acc) 0

/-- Vertex mapped to the reserved certificate coordinate `12`. -/
def missingVertexOfPerm (perm : List Nat) : Nat := perm.idxOf 12

/-- Bitmask of all target vertices except the reserved/missing vertex. -/
def supportMaskExcept (missing : Nat) : Nat := ((1 <<< 13) - 1) - (1 <<< missing)

/-- Permutation-based row identity.  This is semantically cleaner than the order-list format:
the certificate coordinate system is the image of a full permutation of the thirteen vertices. -/
def rowPermIdentityOK (perm targetBlocks certBlocks : List Nat) : Bool :=
  permListOK13 perm &&
  decide (unionMask targetBlocks = supportMaskExcept (missingVertexOfPerm perm)) &&
  decide (targetBlocks.map (relabelMaskByPerm perm) = certBlocks)

/-- Packed split certificate with full-permutation row identity. -/
def splitPackedRowPermCertificateOK
    (perm targetBlocks certBlocks : List Nat) (packedColors : Nat) : Bool :=
  let count := (completionLines 12 certBlocks).length
  rowPermIdentityOK perm targetBlocks certBlocks &&
  splitCertificateOK 12 12 certBlocks (unpackFixed 4 count packedColors)

/-- Fast properness variant of the full-permutation packed certificate. -/
def splitPackedRowPermCertificateFastOK
    (perm targetBlocks certBlocks : List Nat) (packedColors : Nat) : Bool :=
  let count := (completionLines 12 certBlocks).length
  rowPermIdentityOK perm targetBlocks certBlocks &&
  splitCertificateFastOK 12 12 certBlocks (unpackFixed 4 count packedColors)


/-- Five-bit packed permutation position. -/
def packedPermPos (w i : Nat) : Nat := (w >>> (5 * i)) % 32

/-- Kernel-checkable packed permutation of `n` vertices. -/
def packedPermOK (n w : Nat) : Bool :=
  (List.range n).all fun i => decide (packedPermPos w i < n) &&
    (List.range n).all fun j => decide (i = j) || decide (packedPermPos w i ≠ packedPermPos w j)

/-- Relabel a mask by a packed permutation. -/
def relabelMaskByPackedPerm (w b : Nat) : Nat :=
  (List.range 13).foldl
    (fun acc v => if b.testBit v then acc ||| (1 <<< packedPermPos w v) else acc) 0

/-- Vertex mapped to reserved certificate coordinate `12` under a packed permutation. -/
def missingVertexOfPackedPerm (w : Nat) : Nat :=
  (List.range 13).find? (fun v => packedPermPos w v = 12) |>.getD 0

/-- Packed-permutation row identity. -/
def rowPackedPermIdentityOK (w : Nat) (targetBlocks certBlocks : List Nat) : Bool :=
  packedPermOK 13 w &&
  decide (unionMask targetBlocks = supportMaskExcept (missingVertexOfPackedPerm w)) &&
  decide (targetBlocks.map (relabelMaskByPackedPerm w) = certBlocks)

/-- Packed split certificate using a packed full permutation for row identity. -/
def splitPackedPermRowCertificateOK
    (w : Nat) (targetBlocks certBlocks : List Nat) (packedColors : Nat) : Bool :=
  let count := (completionLines 12 certBlocks).length
  rowPackedPermIdentityOK w targetBlocks certBlocks &&
  splitCertificateOK 12 12 certBlocks (unpackFixed 4 count packedColors)


end SplitCert
