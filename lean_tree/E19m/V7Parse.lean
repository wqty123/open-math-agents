import E19m.BS
import E19m.SatQ

open E19BS E19Sat E19AtomicMask E19Atomic E19SatQ E19GroupBits E19Direct E19E2E

namespace E19V7Parse

def facts13 : List ℕ := [479001600, 39916800, 3628800, 362880, 40320, 5040, 720, 120, 24, 6, 2, 1, 1]

def unrankAux : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | w :: ws, r, rem =>
    let q := r / w
    let x := rem.getD q 0
    x :: unrankAux ws (r % w) (rem.eraseIdx q)

def unrankPerm (r : ℕ) : List ℕ := unrankAux facts13 r (List.range 13)

def packPos : List ℕ → ℕ
  | [] => 0
  | x :: xs => (packPos xs <<< 5) ||| x

def parsePerms : ℕ → BS → List ℕ × BS
  | 0, s => ([], s)
  | n+1, s =>
    let (r, s1) := get s 33
    let (ps, s2) := parsePerms n s1
    (packPos (unrankPerm r) :: ps, s2)

def sameChild (nodes : List (List ℕ)) (t : List ℕ) : Bool :=
  nodes.any fun u => decide (u = t)

def imgTarget (core candL : List ℕ) (packed : ℕ) (nodes : List (List ℕ)) (bs : List ℕ) (b : ℕ) : List ℕ :=
  let want := (b :: bs).map (applyMaskPos 13 packed)
  (nodes.find? fun u => setEqB want (blocksOf core candL u)).getD []

/-- Naive golden-output expansion of the v7 saturation stream.  This is for validating
parsing semantics on small cores; the final kernel checker must use streaming validation. -/
def parseGroups (core candL perms : List ℕ) (nodes : List (List ℕ)) (ib : ℕ) :
    List (List ℕ) → BS → List (List ℕ × List QW) × BS
  | [], s => ([], s)
  | t :: ts, s =>
    let bs := blocksOf core candL t
    let ext := t.map fun a => candL.getD a 0
    let cst := costL bs
    let sup := supBits bs
    let rec go (seen : List ℕ) (rest : List ℕ) (s : BS) (acc : List QW) : List QW × BS :=
      match rest with
      | [] => (acc.reverse, s)
      | a :: as =>
        let b := candL.getD a 0
        if !(quickLegal ext cst (b, costof (popc b))) then go seen as s acc
        else if seen.any fun r => sameUnused sup r b then go seen as s acc
        else
          let cls := (List.range candL.length).filter fun x =>
            quickLegal ext cst (candL.getD x 0, costof (popc (candL.getD x 0))) &&
              sameUnused sup b (candL.getD x 0)
          if cls.any fun x => sameChild nodes (insertSorted x t) then
            go (b :: seen) as s ((b, 0, []) :: acc)
          else
            let (pid0, s1) := get s ib
            let tg := imgTarget core candL (perms.getD (pid0+1) 0) nodes bs b
            go (b :: seen) as s1 ((b, pid0+1, tg) :: acc)
    let (gs, s1) := go [] (List.range candL.length) s []
    let (rest, s2) := parseGroups core candL perms nodes ib ts s1
    ((t, gs) :: rest, s2)

end E19V7Parse
