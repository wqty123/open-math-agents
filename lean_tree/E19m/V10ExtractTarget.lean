import E19m.V10Extract

open E19BS E19V7Stream E19V10Extract E19Direct E19Sat E19CandMask E19PackedStatic

namespace E19V10ExtractTarget

/-- Target-aware candidate-wise extraction.  Infeasible exact-support extensions are
skipped without consuming witness bits or producing semantic witness rows. -/
def consumeMaskXTarget (candM candV candT ncand permlib headers entries : ℕ)
    (t : List ℕ) (ib np cst sup target : ℕ) :
    ℕ → ℕ → BS → Bool × BS × Wits
  | 0, _, s => (false, s, [])
  | fuel+1, mask, s =>
    if mask = 0 then (true, s, [])
    else
      let lb := lowbit mask
      let a := Nat.log2 lb
      let bm := bits candM (a*13) 13
      let csup := sup ||| bm
      let ccst := cst + costof (popc bm)
      if !viableSupport target csup ccst then
        consumeMaskXTarget candM candV candT ncand permlib headers entries t ib np cst sup target fuel (mask &&& (mask - 1)) s
      else
        let child := insertSorted a t
        if memT headers entries child 0 then
          let z := consumeMaskXTarget candM candV candT ncand permlib headers entries t ib np cst sup target fuel (mask &&& (mask - 1)) s
          (z.1, z.2.1, (np, child) :: z.2.2)
        else
          let (pid, s1) := get s ib
          let perm := bits permlib (pid*52) 52
          let targetNode := insSortP (imageTupleVSp candM candV candT ncand perm child)
          if decide (pid < np) && memT headers entries targetNode 0 then
            let z := consumeMaskXTarget candM candV candT ncand permlib headers entries t ib np cst sup target fuel (mask &&& (mask - 1)) s1
            (z.1, z.2.1, (pid, targetNode) :: z.2.2)
          else (false, s1, [])

/-- Extraction variant of `travLoopV10Target`. -/
def travLoopXTarget (candM candV pairT inv permlib headers entries : ℕ)
    (allMask m3 m4 m5 : ℕ) (ib np candLen target : ℕ) :
    ℕ → List TravTaskTS → BS → Nodes → Bool × BS × Nodes
  | 0, work, s, acc => (work.isEmpty, s, acc)
  | fuel+1, work, s, acc =>
    match work with
    | [] => (true, s, acc)
    | .node t node cst forb sup :: rest =>
      if 23 < cst || !viableSupport target sup cst then (false, s, acc) else
        let legal := legalMaskF allMask m3 m4 m5 forb cst
        match consumeMaskXTarget candM candV inv candLen permlib headers entries t ib np cst sup target (candLen+1) legal s with
        | (false, s1, _) => (false, s1, acc)
        | (true, s1, ws) =>
          let hdr := bits headers (node*24) 24
          let base := hdr &&& 16383
          let len := hdr >>> 14
          let acc1 := (t, ws) :: acc
          if len = 0 then
            travLoopXTarget candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen target fuel rest s1 acc1
          else
            travLoopXTarget candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen target fuel
              (.childs len base 0 t cst forb sup :: rest) s1 acc1
    | .childs count base i t cst forb sup :: rest =>
      if count = 0 then
        travLoopXTarget candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen target fuel rest s acc
      else
        let ent := bits entries ((base+i)*24) 24
        let idx := ent &&& 1023
        let targetNode := ent >>> 10
        let b := bits candM (idx*13) 13
        let fb := conflictMask pairT candLen (bits candV (idx*24) 24)
        let bc := costof (popc b)
        let ccst := cst+bc
        let csup := sup ||| b
        let valid := appendOnly t idx && decide (idx < candLen) &&
          decide (((forb >>> idx) &&& 1) = 0) && decide (ccst ≤ 23) && decide (t.length < 5) &&
          viableSupport target csup ccst
        if !valid then (false, s, acc) else
          travLoopXTarget candM candV pairT inv permlib headers entries allMask m3 m4 m5 ib np candLen target fuel
            (.node (t ++ [idx]) targetNode ccst (forb ||| fb) csup ::
              .childs (count-1) base (i+1) t cst forb sup :: rest) s acc

end E19V10ExtractTarget
