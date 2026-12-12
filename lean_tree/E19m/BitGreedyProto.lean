/-!
Prototype bit-sliced/simple-greedy line-coloring checker.
No imports; all data planes are natural-number bit lanes.
-/

namespace E19BitGreedy

def foldOr : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| foldOr xs

def chooseGo : Nat → List Nat → Nat → List Nat
  | _, [], _ => []
  | full, f :: fs, used =>
    let s := (full ^^^ used) &&& (full ^^^ f)
    s :: chooseGo full fs (used ||| s)

/-- Choose the least color whose forbidden plane does not contain each row lane. -/
def choose (full : Nat) (forb : List Nat) : List Nat :=
  chooseGo full forb 0

def interLine (a b : List Nat) : Nat :=
  foldOr (List.zipWith (fun x y => x &&& y) a b)

def forbBigColors (cur : List Nat) (prev : List (List Nat × List Nat)) : List Nat :=
  let inters := prev.map fun pp => interLine cur pp.1
  (List.range 7).map fun c =>
    foldOr (List.zipWith (fun inter pp => inter &&& (pp.2.getD c 0)) inters prev)

def colorBigGo : Nat → List (List Nat) → List (List Nat × List Nat) → List (List Nat × List Nat)
  | _, [], acc => acc.reverse
  | full, cur :: rest, acc =>
    let sel := choose full (forbBigColors cur acc)
    colorBigGo full rest ((cur, sel) :: acc)

def zeros : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n+1, width => List.replicate width 0 :: zeros n width

def matOrInto (m : List (List Nat)) (r c : Nat) (x : Nat) : List (List Nat) :=
  let row := m.getD r []
  m.set r (row.set c ((row.getD c 0) ||| x))

def coveredPair (lines : List (List Nat)) (u v : Nat) : Nat :=
  foldOr (lines.map fun lp => (lp.getD u 0) &&& (lp.getD v 0))

def bigForbidPair (lines : List (List Nat)) (cols : List (List Nat)) (u v c : Nat) : Nat :=
  foldOr (List.zipWith (fun lp cc =>
    (((lp.getD u 0) ||| (lp.getD v 0)) &&& (cc.getD c 0))) lines cols)

def pairForbColors (lines : List (List Nat)) (cols : List (List Nat))
    (used : List (List Nat)) (u v : Nat) : List Nat :=
  (List.range 13).map fun c =>
    ((used.getD u []).getD c 0) ||| ((used.getD v []).getD c 0) |||
      bigForbidPair lines cols u v c

def colorPairsGo : Nat → List (List Nat) → List (List Nat) → List (List Nat) → List (Nat × Nat) → Nat → Nat
  | _, _, _, _, [], ok => ok
  | full, lines, cols, used, (u,v) :: rest, ok =>
    let cov := coveredPair lines u v
    let active := full ^^^ cov
    let sel := choose full (pairForbColors lines cols used u v)
    let anysel := foldOr sel
    let ok2 := ok &&& ((full ^^^ active) ||| anysel)
    let used2 := sel.zipIdx.foldl (fun acc sc =>
      let smask := sc.1 &&& active
      let acc1 := matOrInto acc u sc.2 smask
      matOrInto acc1 v sc.2 smask) used
    colorPairsGo full lines cols used2 rest ok2

def pairList13 : List (Nat × Nat) :=
  (List.range 13).flatMap fun u =>
    (List.range' (u+1) (13-u-1)).map fun v => (u,v)

/-- Bit-sliced deterministic greedy test.  Every input line is a list of thirteen vertex
bit-planes; each plane has one bit per row in the batch. -/
def bitGreedyOK (full : Nat) (input : List (List Nat)) : Bool :=
  let colored := colorBigGo full input []
  let bigOK := colored.all fun pp => decide (foldOr pp.2 = full)
  let lines := colored.map Prod.fst
  let cols := colored.map fun pp => pp.2 ++ List.replicate 6 0
  let pairOK := colorPairsGo full lines cols (zeros 13 13) pairList13 full
  bigOK && decide (pairOK = full)

end E19BitGreedy
