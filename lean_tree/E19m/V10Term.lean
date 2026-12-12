import E19m.V7Stream
import E19m.V7Parse
import E19m.Term0

open E19BS E19V7Stream E19V7Parse E19Sat E19AtomicMask E19Atomic E19CandMask E19PackedStatic

namespace E19V10Term

def blockMask (candM x : ℕ) : ℕ := bits candM (x*13) 13

def masksOf (candM : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => blockMask candM x :: masksOf candM xs

def supOf (bs : List ℕ) : ℕ := bs.foldr (· ||| ·) 0

def fallNR : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k+1 => (n - k) * fallNR n k

def ceilLog2Aux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, bits => bits
  | fuel+1, pow, bits =>
    if n ≤ pow then bits else ceilLog2Aux n fuel (pow*2) (bits+1)

def ceilLog2 (n : ℕ) : ℕ := ceilLog2Aux n 64 1 0

def unrankInjAux : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | k+1, r, rem =>
    let w := fallNR (rem.length - 1) k
    let q := r / w
    let x := rem.getD q 0
    x :: unrankInjAux k (r % w) (rem.eraseIdx q)

def unrankInj (r m : ℕ) : List ℕ := unrankInjAux m r (List.range 13)

def pop13 (x : ℕ) : ℕ :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) +
  ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1) +
  ((x >>> 8) &&& 1) + ((x >>> 9) &&& 1) + ((x >>> 10) &&& 1) + ((x >>> 11) &&& 1) + ((x >>> 12) &&& 1)

def lowestColorStep (x : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel+1, acc =>
    if (x >>> acc) &&& 1 = 1 then acc else lowestColorStep x fuel (acc+1)

def lowestColor (x : ℕ) : ℕ := lowestColorStep x 13 0

structure Best where
  idx : ℕ
  avail : ℕ
  initial : ℕ
deriving Inhabited

def scanBestStep (forb : List ℕ) (usedB usedC : ℕ) : ℕ → ℕ → Best → Best
  | 0, _, b => b
  | fuel+1, i, b =>
    let fm := forb.getD i 8191
    let avmask := fm ^^^ 8191
    let av := pop13 (avmask &&& (8191 ^^^ usedC))
    let ini := pop13 avmask
    let better :=
      if Nat.land usedB (Nat.shiftLeft 1 i) != 0 then false
      else if b.idx = 99 then true
      else if av < b.avail then true
      else if av = b.avail && ini < b.initial then true
      else false
    scanBestStep forb usedB usedC fuel (i+1) (if better then { idx := i, avail := av, initial := ini } else b)

def scanBest (m : ℕ) (forb : List ℕ) (usedB usedC : ℕ) : ℕ :=
  (scanBestStep forb usedB usedC m 0 { idx := 99, avail := 99, initial := 99 }).idx

def greedyStep (m : ℕ) (forb : List ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, out => out
  | fuel+1, usedB, usedC, out =>
    if usedB = (Nat.shiftLeft 1 m) - 1 then out else
      let j := scanBest m forb usedB usedC
      let fm := forb.getD j 8191
      let avmask := (fm ^^^ 8191) &&& (8191 ^^^ usedC)
      let c := lowestColor avmask
      greedyStep m forb fuel (Nat.lor usedB (Nat.shiftLeft 1 j)) (Nat.lor usedC (Nat.shiftLeft 1 c)) ((j,c) :: out)

def placePairs (m : ℕ) : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], out => out
  | (j,c) :: rest, out => placePairs m rest (out.set j c)

def greedyAssign (m : ℕ) (forb : List ℕ) : List ℕ :=
  placePairs m (greedyStep m forb m 0 0 []) (List.replicate m 0)

/-- Untrusted greedy-MRV assignment oracle in the relabeled identity-modulo coordinates.
Its output is only a hint: `termRowOK` still checks the full `modCertOK` certificate. -/
def greedyPacked (w : ℕ) (blocks : List ℕ) : ℕ :=
  let tb := blocks.map (applyMaskPos 13 w)
  let forb := tb.map (forbOf 13 tb)
  packPos (greedyAssign blocks.length forb)

def checkType0Greedy (w : ℕ) (blocks : List ℕ) : Bool :=
  termRowOK 13 w blocks (greedyPacked w blocks)

def pairCovered (blocks : List ℕ) (u v : ℕ) : Bool :=
  blocks.any fun B => B.testBit u && B.testBit v

/-- Uncovered pairs in the same ascending `(u,v)` order as the Python verifier. -/
def uncoveredEdges (blocks : List ℕ) : List (ℕ × ℕ) :=
  (List.range 13).foldr (fun u acc =>
    (List.range 13).foldr (fun v acc2 =>
      if u < v && !pairCovered blocks u v then (u,v) :: acc2 else acc2) acc) []

def readNibbles : ℕ → BS → List ℕ × BS
  | 0, s => ([], s)
  | n+1, s =>
    let (x, s1) := get s 4
    let (xs, s2) := readNibbles n s1
    (x :: xs, s2)

def checkType1Local (blocks : List ℕ) (packed : ℕ) (ov : List (ℕ × ℕ × ℕ)) : Bool :=
  blocks.all (· < 8192) && modCertOK 13 blocks packed ov

def termRowType1 (blocks : List ℕ) (s : BS) : Bool × BS :=
  let (bcs, s1) := readNibbles blocks.length s
  let edges := uncoveredEdges blocks
  let (cols, s2) := readNibbles edges.length s1
  let packed := packPos bcs
  let ov := (edges.zip cols).map fun e => (e.1.1, e.1.2, e.2)
  (checkType1Local blocks packed ov, s2)

def termRowM0 (perms : List ℕ) (pbits : ℕ) (blocks : List ℕ) (s : BS) : Bool × BS :=
  let (typ, s1) := get s 1
  if typ != 0 then termRowType1 blocks s1 else
    let (pi, s2) := get s1 pbits
    let (mode, s3) := get s2 1
    let w := perms.getD pi 0
    if mode = 0 then (checkType0Greedy w blocks, s3) else
      let m := blocks.length
      let rb := ceilLog2 (fallNR 13 m)
      let (rank, s4) := get s3 rb
      let packed := packPos (unrankInj rank m)
      (termRowOK 13 w blocks packed, s4)

/-- Preorder terminal-row validation over the packed static trie.  The v10 bitstream
contains one row exactly for nodes whose support has at least 12 vertices.  This small-core
prototype accepts only type0/mode0 rows (the only rows occurring in core7). -/
def termLoopT (candM headers entries : ℕ) (core : List ℕ) (perms : List ℕ) (pbits candLen : ℕ) :
    ℕ → List TravTask → BS → Bool × BS
  | 0, work, s => (work.isEmpty, s)
  | fuel+1, work, s =>
    match work with
    | [] => (true, s)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s) else
        let hdr := bits headers (node*24) 24
        let base := hdr &&& 16383
        let len := hdr >>> 14
        let blocks := core ++ masksOf candM t
        let big := decide (12 ≤ popc (supOf blocks))
        match (if big then termRowM0 perms pbits blocks s else (true, s)) with
        | (false, s1) => (false, s1)
        | (true, s1) =>
          if len = 0 then termLoopT candM headers entries core perms pbits candLen fuel rest s1
          else termLoopT candM headers entries core perms pbits candLen fuel
            (.childs len base 0 t cst forb :: rest) s1
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        termLoopT candM headers entries core perms pbits candLen fuel rest s
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let target := ent >>> 10
        let b := bits candM (idx*13) 13
        let valid := appendOnly t idx && decide (idx < candLen) && decide (t.length < 5)
        if !valid then (false, s) else
          termLoopT candM headers entries core perms pbits candLen fuel
            (.node (t ++ [idx]) target 0 0 :: .childs (count-1) base (i+1) t cst forb :: rest) s

def termLoopTE (candM headers entries : ℕ) (core : List ℕ) (perms : List ℕ) (pbits candLen target : ℕ) :
    ℕ → List TravTask → BS → Bool × BS
  | 0, work, s => (work.isEmpty, s)
  | fuel+1, work, s =>
    match work with
    | [] => (true, s)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s) else
        let hdr := bits headers (node*24) 24
        let base := hdr &&& 16383
        let len := hdr >>> 14
        let blocks := core ++ masksOf candM t
        let big := decide (popc (supOf blocks) = target)
        match (if big then termRowM0 perms pbits blocks s else (true, s)) with
        | (false, s1) => (false, s1)
        | (true, s1) =>
          if len = 0 then termLoopTE candM headers entries core perms pbits candLen target fuel rest s1
          else termLoopTE candM headers entries core perms pbits candLen target fuel
            (.childs len base 0 t cst forb :: rest) s1
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        termLoopTE candM headers entries core perms pbits candLen target fuel rest s
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let target := ent >>> 10
        let valid := appendOnly t idx && decide (idx < candLen) && decide (t.length < 5)
        if !valid then (false, s) else
          termLoopTE candM headers entries core perms pbits candLen target fuel
            (.node (t ++ [idx]) target 0 0 :: .childs (count-1) base (i+1) t cst forb :: rest) s


end E19V10Term
