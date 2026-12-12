import E19m.V7Stream

open E19BS E19V7Stream E19Sat E19CandMask E19PackedStatic E19Direct

namespace E19V10Extract

abbrev Wits := List (ℕ × List ℕ)
abbrev Nodes := List (List ℕ × Wits)

/-- Convert a v10 packed-nibble permutation to the legacy 5-bit positional encoding
used by the already-proved `applyMaskPos`/`posEquiv` semantic bridge. -/
def posOfPackedStep (p : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel+1, acc =>
    let x := 13 - (fuel+1)
    posOfPackedStep p fuel (acc ||| (dig p x <<< (5*x)))

def posOfPacked (p : ℕ) : ℕ := posOfPackedStep p 13 0

def identityPos13 : ℕ := 14242959524133701664

/-- Candidate-wise witness consumption which also returns witnesses in the exact
order expected by the explicit semantic `satOK` checker.  Direct children use the
artificial identity permutation index `np` (the identity is appended to `perms`). -/
def consumeCandidatesX (candV candT ncand permlib headers entries : ℕ) (t : List ℕ) (ib np : ℕ) :
    List ℕ → BS → Bool × BS × Wits
  | [], s => (true, s, [])
  | a :: as, s =>
    let child := insertSorted a t
    if memT headers entries child 0 then
      let z := consumeCandidatesX candV candT ncand permlib headers entries t ib np as s
      (z.1, z.2.1, (np, child) :: z.2.2)
    else
      let (pid, s1) := get s ib
      let perm := bits permlib (pid*52) 52
      let target := insSortP (imageTupleV candV candT ncand perm child)
      if decide (pid < np) && memT headers entries target 0 then
        let z := consumeCandidatesX candV candT ncand permlib headers entries t ib np as s1
        (z.1, z.2.1, (pid, target) :: z.2.2)
      else (false, s1, [])

/-- Extraction variant of the production explicit-stack traversal.  It performs the
same checks as `travLoopV10`, but records each node's semantic witness list.  Nodes are
accumulated in reverse completion order; saturation soundness is order-insensitive. -/
def travLoopX (candM candV ftab width inv permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np candLen : ℕ) :
    ℕ → List TravTask → BS → Nodes → Bool × BS × Nodes
  | 0, work, s, acc => (work.isEmpty, s, acc)
  | fuel+1, work, s, acc =>
    match work with
    | [] => (true, s, acc)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s, acc) else
        let legal := enumBits (legalMaskF allMask m3 m4 m5 forb cst)
        match consumeCandidatesX candV inv candLen permlib headers entries t ib np legal s with
        | (false, s1, _) => (false, s1, acc)
        | (true, s1, ws) =>
          let hdr := bits headers (node*24) 24
          let base := hdr &&& 16383
          let len := hdr >>> 14
          let acc1 := (t, ws) :: acc
          if len = 0 then
            travLoopX candM candV ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel rest s1 acc1
          else
            travLoopX candM candV ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel
              (.childs len base 0 t cst forb :: rest) s1 acc1
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        travLoopX candM candV ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel rest s acc
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let target := ent >>> 10
        let b := bits candM (idx*13) 13
        let fb := bits ftab (idx*width) width
        let bc := costof (popc b)
        let valid := appendOnly t idx && decide (idx < candLen) &&
          decide (((forb >>> idx) &&& 1) = 0) && decide (cst + bc ≤ 23) && decide (t.length < 5)
        if !valid then (false, s, acc) else
          travLoopX candM candV ftab width inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel
            (.node (t ++ [idx]) target (cst+bc) (forb ||| fb) ::
              .childs (count-1) base (i+1) t cst forb :: rest) s acc


/-- Extraction variant of the production explicit-stack traversal.  It performs the
same checks as `travLoopV10`, but records each node's semantic witness list.  Nodes are
accumulated in reverse completion order; saturation soundness is order-insensitive. -/
def travLoopXP (candM candV pairT inv permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np candLen : ℕ) :
    ℕ → List TravTask → BS → Nodes → Bool × BS × Nodes
  | 0, work, s, acc => (work.isEmpty, s, acc)
  | fuel+1, work, s, acc =>
    match work with
    | [] => (true, s, acc)
    | .node t node cst forb :: rest =>
      if 23 < cst then (false, s, acc) else
        let legal := enumBits (legalMaskF allMask m3 m4 m5 forb cst)
        match consumeCandidatesX candV inv candLen permlib headers entries t ib np legal s with
        | (false, s1, _) => (false, s1, acc)
        | (true, s1, ws) =>
          let hdr := bits headers (node*24) 24
          let base := hdr &&& 16383
          let len := hdr >>> 14
          let acc1 := (t, ws) :: acc
          if len = 0 then
            travLoopXP candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel rest s1 acc1
          else
            travLoopXP candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel
              (.childs len base 0 t cst forb :: rest) s1 acc1
    | .childs count base i t cst forb :: rest =>
      if count = 0 then
        travLoopXP candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel rest s acc
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let target := ent >>> 10
        let b := bits candM (idx*13) 13
        let fb := conflictMask pairT candLen (bits candV (idx*24) 24)
        let bc := costof (popc b)
        let valid := appendOnly t idx && decide (idx < candLen) &&
          decide (((forb >>> idx) &&& 1) = 0) && decide (cst + bc ≤ 23) && decide (t.length < 5)
        if !valid then (false, s, acc) else
          travLoopXP candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen fuel
            (.node (t ++ [idx]) target (cst+bc) (forb ||| fb) ::
              .childs (count-1) base (i+1) t cst forb :: rest) s acc

end E19V10Extract
