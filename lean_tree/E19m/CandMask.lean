import E19m.SatQ

open E19Sat E19AtomicMask E19Atomic

namespace E19CandMask

def lowbit (x : ℕ) : ℕ := x ^^^ (x &&& (x - 1))

def enumBitsAux : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc.reverse
  | fuel+1, x, acc =>
    if x = 0 then acc.reverse
    else
      let lb := lowbit x
      enumBitsAux fuel (x &&& (x - 1)) (Nat.log2 lb :: acc)

/-- Enumerate set-bit indices in increasing order. Fuel can be the bit width. -/
def enumBits (x : ℕ) : List ℕ := enumBitsAux 1024 x []

def idxBitset (xs : List ℕ) : ℕ :=
  (xs.zipIdx).foldr (fun xi acc => acc ||| (1 <<< xi.2)) 0

def incompat (a b : ℕ) : Bool := clear (a &&& b) != 0

def forbidForBlock (candL : List ℕ) (b : ℕ) : ℕ :=
  (candL.zipIdx).foldr (fun xi acc => if incompat b xi.1 then acc ||| (1 <<< xi.2) else acc) 0

def forbidIdxTable (candL : List ℕ) : List ℕ := candL.map (forbidForBlock candL)

def coreForbid (core candL : List ℕ) : ℕ :=
  core.foldr (fun b acc => acc ||| forbidForBlock candL b) 0

def sizeMask (candL : List ℕ) (size : ℕ) : ℕ :=
  (candL.zipIdx).foldr (fun xi acc => if popc xi.1 = size then acc ||| (1 <<< xi.2) else acc) 0

def costMask (m3 m4 m5 rem : ℕ) : ℕ :=
  (if 2 ≤ rem then m3 else 0) ||| (if 5 ≤ rem then m4 else 0) ||| (if 9 ≤ rem then m5 else 0)

/-- Candidate-index bitset of legal additions.  Already-present candidates are automatically
forbidden because a block intersects itself in at least two vertices. -/
def legalMask (allMask coreMask m3 m4 m5 : ℕ) (ftab : List ℕ) (t : List ℕ) (cst : ℕ) : ℕ :=
  let extMask := t.foldr (fun a acc => acc ||| ftab.getD a 0) 0
  let forbidden := coreMask ||| extMask
  costMask m3 m4 m5 (23 - cst) &&& (allMask ^^^ forbidden)

def legalIdxsOld (candL ext : List ℕ) (cst : ℕ) : List ℕ :=
  (List.range candL.length).filter fun a =>
    quickLegal ext cst (candL.getD a 0, costof (popc (candL.getD a 0)))

end E19CandMask
