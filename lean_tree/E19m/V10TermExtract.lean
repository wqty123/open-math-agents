import E19m.V10Term

open E19BS E19V7Stream E19V7Parse E19V10Term E19Sat E19CandMask E19PackedStatic E19E2E E19AtomicMask E19Atomic

namespace E19V10TermExtract

abbrev TRows := List (List ℕ × TW)

/-- Terminal row extraction.  Greedy assignment is only an untrusted oracle: the
returned witness is still exactly what the proved semantic `termRow` checker validates. -/
def termRowX (perms : List ℕ) (pbits : ℕ) (blocks : List ℕ) (s : BS) : Bool × BS × TW :=
  let (typ, s1) := get s 1
  if typ != 0 then
    let (bcs, sb) := readNibbles blocks.length s1
    let edges := uncoveredEdges blocks
    let (cols, sc) := readNibbles edges.length sb
    let packed := packPos bcs
    let ov := (edges.zip cols).map fun e => (e.1.1, e.1.2, e.2)
    (checkType1Local blocks packed ov, sc, .t1 packed ov)
  else
    let (pi, s2) := get s1 pbits
    let (mode, s3) := get s2 1
    let w := perms.getD pi 0
    if mode = 0 then
      let packed := greedyPacked w blocks
      (termRowOK 13 w blocks packed, s3, .t0 w packed)
    else
      let m := blocks.length
      let rb := ceilLog2 (fallNR 13 m)
      let (rank, s4) := get s3 rb
      let packed := packPos (unrankInj rank m)
      (termRowOK 13 w blocks packed, s4, .t0 w packed)

/-- Explicit-stack terminal traversal recording one terminal witness per trie node. -/
def termLoopX (candM headers entries : ℕ) (core : List ℕ) (perms : List ℕ) (pbits candLen : ℕ) :
    ℕ → List TravTask → BS → TRows → Bool × BS × TRows
  | 0, work, s, acc => (work.isEmpty, s, acc)
  | fuel+1, work, s, acc =>
    match work with
    | [] => (true, s, acc)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s, acc) else
        let hdr := bits headers (node*24) 24
        let base := hdr &&& 16383
        let len := hdr >>> 14
        let blocks := core ++ masksOf candM t
        let big := decide (12 ≤ popc (supOf blocks))
        match (if big then termRowX perms pbits blocks s else (true, s, .none)) with
        | (false, s1, _) => (false, s1, acc)
        | (true, s1, tw) =>
          let acc1 := (t, tw) :: acc
          if len = 0 then termLoopX candM headers entries core perms pbits candLen fuel rest s1 acc1
          else termLoopX candM headers entries core perms pbits candLen fuel
            (.childs len base 0 t cst forb :: rest) s1 acc1
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        termLoopX candM headers entries core perms pbits candLen fuel rest s acc
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let target := ent >>> 10
        let valid := appendOnly t idx && decide (idx < candLen) && decide (t.length < 5)
        if !valid then (false, s, acc) else
          termLoopX candM headers entries core perms pbits candLen fuel
            (.node (t ++ [idx]) target 0 0 :: .childs (count-1) base (i+1) t cst forb :: rest) s acc

def lookupTW : TRows → List ℕ → TW
  | [], _ => .none
  | (t,w) :: rs, u => if t = u then w else lookupTW rs u

def termsFor (nodes : List (List ℕ)) (rows : TRows) : List TW :=
  nodes.map fun t => lookupTW rows t

def termLoopXE (candM headers entries : ℕ) (core : List ℕ) (perms : List ℕ) (pbits candLen target : ℕ) :
    ℕ → List TravTask → BS → TRows → Bool × BS × TRows
  | 0, work, s, acc => (work.isEmpty, s, acc)
  | fuel+1, work, s, acc =>
    match work with
    | [] => (true, s, acc)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s, acc) else
        let hdr := bits headers (node*24) 24
        let base := hdr &&& 16383
        let len := hdr >>> 14
        let blocks := core ++ masksOf candM t
        let big := decide (popc (supOf blocks) = target)
        match (if big then termRowX perms pbits blocks s else (true, s, .none)) with
        | (false, s1, _) => (false, s1, acc)
        | (true, s1, tw) =>
          let acc1 := (t, tw) :: acc
          if len = 0 then termLoopXE candM headers entries core perms pbits candLen target fuel rest s1 acc1
          else termLoopXE candM headers entries core perms pbits candLen target fuel
            (.childs len base 0 t cst forb :: rest) s1 acc1
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        termLoopXE candM headers entries core perms pbits candLen target fuel rest s acc
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let target := ent >>> 10
        let valid := appendOnly t idx && decide (idx < candLen) && decide (t.length < 5)
        if !valid then (false, s, acc) else
          termLoopXE candM headers entries core perms pbits candLen target fuel
            (.node (t ++ [idx]) target 0 0 :: .childs (count-1) base (i+1) t cst forb :: rest) s acc

end E19V10TermExtract
